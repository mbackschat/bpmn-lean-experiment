import {
  execFileSync,
  spawnSync,
} from "node:child_process";
import {
  existsSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { homedir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

type Exists = (candidate: string) => boolean;
type JavaMajorVersion = (home: string) => number | undefined;

export type ResolveJavaHomeOptions = Readonly<{
  environment?: NodeJS.ProcessEnv;
  platform?: NodeJS.Platform;
  exists?: Exists;
  javaMajorVersion?: JavaMajorVersion;
  resolveMacJavaHome?: () => string | undefined;
  resolvePathJava?: () => string | undefined;
  sdkmanJavaHome?: () => string | undefined;
}>;

export function resolveJavaHome(
  options: ResolveJavaHomeOptions = {},
): string {
  const environment = options.environment ?? process.env;
  const platform = options.platform ?? process.platform;
  const exists = options.exists ?? existsSync;
  const javaMajorVersion =
    options.javaMajorVersion ?? defaultJavaMajorVersion;
  const resolveMacJavaHome =
    options.resolveMacJavaHome ?? defaultMacJavaHome;
  const resolvePathJava =
    options.resolvePathJava ?? defaultPathJava;
  const sdkmanJavaHome =
    options.sdkmanJavaHome ?? (() => defaultSdkmanJavaHome(environment));

  const configured = environment.BPMN_JAVA_HOME;
  if (configured !== undefined && configured.length > 0) {
    requireJavaHome(
      configured,
      "BPMN_JAVA_HOME",
      exists,
      javaMajorVersion,
    );
    return configured;
  }

  // The project's `.sdkmanrc` pin is read here, not through SDKMAN's `sdkman_auto_env`, which switches Java only when an
  // interactive shell changes directory: scripts, agents and IDE tasks never see it. An installed pin that is not Java 21
  // is a broken pin and fails; an uninstalled one falls through to the host's Java 21, as on runners without SDKMAN.
  const pinned = sdkmanJavaHome();
  if (pinned !== undefined && exists(path.join(pinned, "bin", "java"))) {
    requireJavaHome(pinned, ".sdkmanrc", exists, javaMajorVersion);
    return pinned;
  }

  const hostJavaHome = environment.JAVA_HOME;
  if (
    hostJavaHome !== undefined &&
    hostJavaHome.length > 0 &&
    isJava21Home(hostJavaHome, exists, javaMajorVersion)
  ) {
    return hostJavaHome;
  }

  if (platform === "darwin") {
    const discovered = resolveMacJavaHome();
    if (
      discovered !== undefined &&
      isJava21Home(discovered, exists, javaMajorVersion)
    ) {
      return discovered;
    }
  }

  const platformCandidates =
    platform === "darwin"
      ? [
          "/opt/homebrew/opt/openjdk@21",
          "/usr/local/opt/openjdk@21",
        ]
      : [
          "/usr/lib/jvm/java-21-openjdk-amd64",
          "/usr/lib/jvm/java-21-openjdk-arm64",
        ];
  const candidate = platformCandidates.find(
    (home) => isJava21Home(home, exists, javaMajorVersion),
  );
  if (candidate !== undefined) {
    return candidate;
  }

  const javaExecutable = resolvePathJava();
  if (javaExecutable !== undefined) {
    const derived = path.dirname(path.dirname(javaExecutable));
    if (isJava21Home(derived, exists, javaMajorVersion)) {
      return derived;
    }
  }

  throw new Error(
    "Java 21 home was not found; run `sdk env install` for the .sdkmanrc pin, or set BPMN_JAVA_HOME or JAVA_HOME",
  );
}

function requireJavaHome(
  home: string,
  variable: string,
  exists: Exists,
  javaMajorVersion: JavaMajorVersion,
): void {
  if (!exists(path.join(home, "bin", "java"))) {
    throw new Error(`${variable} does not contain bin/java: ${home}`);
  }
  const majorVersion = javaMajorVersion(home);
  if (majorVersion !== 21) {
    throw new Error(
      `${variable} must identify Java 21, found ${majorVersion ?? "unknown"}: ${home}`,
    );
  }
}

function isJava21Home(
  home: string,
  exists: Exists,
  javaMajorVersion: JavaMajorVersion,
): boolean {
  return (
    exists(path.join(home, "bin", "java")) &&
    javaMajorVersion(home) === 21
  );
}

/** The Java candidate a `.sdkmanrc` text pins (`java=<identifier>`), if it pins one. */
export function sdkmanrcJava(text: string): string | undefined {
  const line = text
    .split("\n")
    .map((entry) => entry.trim())
    .find((entry) => entry.startsWith("java="));
  const identifier = line?.slice("java=".length).trim();
  return identifier === undefined || identifier.length === 0 ? undefined : identifier;
}

/** The SDKMAN home of the repository's `.sdkmanrc` Java pin, installed or not; `undefined` without a pin. */
function defaultSdkmanJavaHome(environment: NodeJS.ProcessEnv): string | undefined {
  let text: string;
  try {
    text = readFileSync(new URL("../.sdkmanrc", import.meta.url), "utf8");
  } catch {
    return undefined;
  }
  const identifier = sdkmanrcJava(text);
  const root = environment.SDKMAN_DIR ?? path.join(homedir(), ".sdkman");
  return identifier === undefined ? undefined : path.join(root, "candidates", "java", identifier);
}

function defaultMacJavaHome(): string | undefined {
  try {
    return execFileSync(
      "/usr/libexec/java_home",
      ["-v", "21"],
      { encoding: "utf8" },
    ).trim();
  } catch {
    return undefined;
  }
}

function defaultPathJava(): string | undefined {
  try {
    const executable = execFileSync(
      "/usr/bin/env",
      ["sh", "-c", "command -v java"],
      { encoding: "utf8" },
    ).trim();
    return executable.length === 0
      ? undefined
      : realpathSync(executable);
  } catch {
    return undefined;
  }
}

function defaultJavaMajorVersion(home: string): number | undefined {
  const result = spawnSync(
    path.join(home, "bin", "java"),
    ["-version"],
    { encoding: "utf8" },
  );
  const output = `${result.stdout ?? ""}\n${result.stderr ?? ""}`;
  const match = /version "(?:1\.)?(\d+)/u.exec(output);
  return match === null
    ? undefined
    : Number.parseInt(match[1]!, 10);
}

if (
  process.argv[1] !== undefined &&
  process.argv[1] === fileURLToPath(import.meta.url)
) {
  process.stdout.write(`${resolveJavaHome()}\n`);
}
