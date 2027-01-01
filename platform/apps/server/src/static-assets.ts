import { createHash } from "node:crypto";
import {
  access,
  constants,
  readFile,
  realpath,
  stat,
} from "node:fs/promises";
import {
  basename,
  extname,
  isAbsolute,
  relative,
  resolve,
  sep,
} from "node:path";

import { webBuildMetaName } from "@bpmn-lean/platform-contracts";

import { PlatformConfigurationError } from "./configuration-error.js";
import type { PlatformHttpRoute } from "./http-adapter.js";

const immutableAssetPattern = /-[A-Za-z0-9_-]{8}\.[A-Za-z0-9]+$/u;

const contentTypes = new Map<string, string>([
  [".css", "text/css; charset=utf-8"],
  [".gif", "image/gif"],
  [".html", "text/html; charset=utf-8"],
  [".ico", "image/x-icon"],
  [".jpeg", "image/jpeg"],
  [".jpg", "image/jpeg"],
  [".js", "text/javascript; charset=utf-8"],
  [".json", "application/json; charset=utf-8"],
  [".map", "application/json; charset=utf-8"],
  [".png", "image/png"],
  [".svg", "image/svg+xml; charset=utf-8"],
  [".webp", "image/webp"],
  [".woff", "font/woff"],
  [".woff2", "font/woff2"],
]);

/** One web build directory as a server serves it. */
export type StaticAssets = Readonly<{
  /** The terminal GET/HEAD route of the directory's files. */
  route: PlatformHttpRoute;
  /** What names this build (`webBuildHeaderName`), `null` where the directory had no `index.html` at the start. */
  webBuild: string | null;
}>;

/**
 * Serves one immutable web build directory, which must exist now. Its `index.html` is read now and served as it was, naming
 * its build, so that the page and the answers cannot name two builds; every other file is read at each request.
 */
export async function createStaticAssets(rootDirectory: string): Promise<StaticAssets> {
  const realRoot = await resolveRoot(rootDirectory);
  const indexPath = resolve(realRoot, "index.html");
  const built = await readContainedFile(realRoot, "index.html").catch(asWrongRoot);
  const webBuild = built === null ? null : createHash("sha256").update(built).digest("hex");
  const index = built === null || webBuild === null ? null : namingItsBuild(built, webBuild);
  const read = async (relativePath: string): Promise<Buffer | null> =>
    index !== null && resolve(realRoot, relativePath) === indexPath ? index : await readContainedFile(realRoot, relativePath);

  const route: PlatformHttpRoute = async (request) => {
    if (request.method !== "GET" && request.method !== "HEAD") return null;
    const pathname = decodePathname(request.url);
    if (pathname === null || isApiPath(pathname)) return null;

    const requestedPath = pathname === "/" ? "index.html" : pathname.slice(1);
    const direct = await read(requestedPath);
    if (direct !== null) return fileResponse(request.method, requestedPath, direct);
    if (!isSpaPath(pathname)) return null;

    const page = await read("index.html");
    return page === null ? null : fileResponse(request.method, "index.html", page);
  };
  return { route, webBuild };
}

/** `built` with the tag that names it at the end of its head. A file without a head is served as it is. */
function namingItsBuild(built: Buffer, webBuild: string): Buffer {
  const at = built.indexOf("</head>");
  if (at === -1) return built;
  const tag = Buffer.from(`<meta name="${webBuildMetaName}" content="${webBuild}">`);
  return Buffer.concat([built.subarray(0, at), tag, built.subarray(at)]);
}

const wrongRoot = "PLATFORM_WEB_ASSET_DIRECTORY must name a directory that the server can read";

const wrongRootCodes: ReadonlySet<unknown> = new Set(["ENOENT", "ENOTDIR", "EACCES", "ELOOP", "ENAMETOOLONG"]);

async function resolveRoot(rootDirectory: string): Promise<string> {
  // `resolve` takes an empty path for the working directory, which would then be served.
  if (rootDirectory.trim().length === 0) throw new PlatformConfigurationError(wrongRoot);
  try {
    const root = await realpath(resolve(rootDirectory));
    await access(root, constants.R_OK | constants.X_OK);
    if ((await stat(root)).isDirectory()) return root;
  } catch (error: unknown) {
    asWrongRoot(error);
  }
  throw new PlatformConfigurationError(wrongRoot);
}

/** Ends the start over a directory or an `index.html` that cannot be read, without the path that `error` names. */
function asWrongRoot(error: unknown): never {
  if (!(error instanceof Error && "code" in error && wrongRootCodes.has(error.code))) throw error;
  throw new PlatformConfigurationError(wrongRoot);
}

function decodePathname(url: string): string | null {
  try {
    const pathname = decodeURIComponent(new URL(url).pathname);
    if (
      !pathname.startsWith("/")
      || pathname.includes("\0")
      || pathname.includes("\\")
    ) {
      return null;
    }
    const segments = pathname.split("/");
    return segments.some((segment) => segment === "." || segment === "..")
      ? null
      : pathname;
  } catch {
    return null;
  }
}

function isApiPath(pathname: string): boolean {
  return pathname === "/api" || pathname.startsWith("/api/");
}

function isSpaPath(pathname: string): boolean {
  if (pathname === "/assets" || pathname.startsWith("/assets/")) return false;
  return pathname === "/" || extname(pathname) === "";
}

async function readContainedFile(
  root: string,
  relativePath: string,
): Promise<Buffer | null> {
  try {
    const candidate = resolve(root, relativePath);
    if (!isContained(root, candidate)) return null;
    const resolvedFile = await realpath(candidate);
    if (!isContained(root, resolvedFile)) return null;
    const metadata = await stat(resolvedFile);
    return metadata.isFile() ? await readFile(resolvedFile) : null;
  } catch (error: unknown) {
    if (isNoFile(error)) return null;
    throw error;
  }
}

function isContained(root: string, candidate: string): boolean {
  const pathFromRoot = relative(root, candidate);
  return pathFromRoot === ""
    || (!isAbsolute(pathFromRoot) && pathFromRoot !== ".." && !pathFromRoot.startsWith(`..${sep}`));
}

/** Whether `error` says that there is no such file. No file has a name too long for the system either. */
function isNoFile(error: unknown): boolean {
  if (!(error instanceof Error) || !("code" in error)) return false;
  return error.code === "ENOENT" || error.code === "ENOTDIR" || error.code === "ENAMETOOLONG";
}

function fileResponse(
  method: string,
  relativePath: string,
  contents: Buffer,
): Response {
  const headers = new Headers({
    "cache-control": cacheControl(relativePath),
    "content-length": String(contents.byteLength),
    "content-type": contentTypes.get(extname(relativePath).toLowerCase())
      ?? "application/octet-stream",
  });
  return new Response(method === "HEAD" ? null : contents, { headers });
}

function cacheControl(relativePath: string): string {
  return relativePath.startsWith("assets/")
    && immutableAssetPattern.test(basename(relativePath))
    ? "public, max-age=31536000, immutable"
    : "no-cache";
}
