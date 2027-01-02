/**
 * What a push of `hosted-start.ts` would publish and must not: an address that the remote's mainline has never published,
 * an author's address in a file, a path of a computer, a key or a certificate, in any commit that the remote does not
 * hold yet.
 */

export type Commit = Readonly<{ sha: string; authorEmail: string; committerEmail: string; message: string; addedLines: ReadonlyArray<Readonly<{ file: string; line: string }>> }>;

/** GitHub's own addresses for publication, under which its workflows and its merges commit. */
const GITHUB_ADDRESS = /(?:^noreply@github\.com|@users\.noreply\.github\.com)$/u;
const LOCAL_PATHS = [/\/Users\/[A-Za-z]/u, /\/private\/tmp\//u, /\/var\/folders\//u, /[A-Z]:\\+Users\\/u];
const KEYS = [
  /-----BEGIN [A-Z0-9 ]*PRIVATE KEY/u, /-----BEGIN [A-Z0-9 ]*CERTIFICATE-----/u, /\bgh[pousr]_[A-Za-z0-9]{30,}/u,
  /\bgithub_pat_\w{30,}/u, /\bsk-ant-[\w-]{20,}/u, /\bAKIA[0-9A-Z]{16}\b/u,
];

/** What the commits would publish that must not be; a finding names the place and the kind, never the text found. */
export function privateFindings(commits: readonly Commit[], home: string, published: ReadonlySet<string>): string[] {
  // An author's address is published by the commit's author line, and belongs into no file.
  const addresses = [...published].filter((email) => !GITHUB_ADDRESS.test(email));
  // A home directory of one segment, such as that of root, is part of every container's paths.
  const own = home.split("/").filter(Boolean).length >= 2 ? home : null;
  const kind = (text: string, local: readonly RegExp[]): string | null =>
    KEYS.some((key) => key.test(text)) ? "a key or certificate"
      : local.some((pattern) => pattern.test(text)) || (own !== null && text.includes(own)) ? "a path of a computer" : null;
  const findings = new Set<string>();
  for (const { sha, authorEmail, committerEmail, message, addedLines } of commits) {
    const place = sha.slice(0, 9);
    if (![authorEmail, committerEmail].every((email) => published.has(email) || GITHUB_ADDRESS.test(email))) {
      findings.add(`${place}: the author's or committer's address has never been published here`);
    }
    // A message has no business with any home directory; a changed file may name one inside a container.
    const inMessage = kind(message, [...LOCAL_PATHS, /\/home\/[a-z]/u]);
    if (inMessage !== null) findings.add(`${place} message: ${inMessage}`);
    for (const { file, line } of addedLines) {
      const found = kind(line, LOCAL_PATHS) ?? (addresses.some((email) => line.includes(email)) ? "an author's address" : null);
      if (found !== null) findings.add(`${place} ${file}: ${found}`);
    }
  }
  return [...findings];
}

/** Reads `git log -p` written with the format of `publishedCommits`. */
export function parseCommits(log: string): Commit[] {
  return log.split(/\u0001(?=[0-9a-f]{40}\u0000)/u).filter((record) => record.length > 0).map((record) => {
    const [sha = "", authorEmail = "", committerEmail = "", message = "", ...patch] = record.split("\u0000");
    const addedLines: Array<{ file: string; line: string }> = [];
    let file = "";
    let inHunk = false;
    for (const line of patch.join("\u0000").split("\n")) {
      if (line.startsWith("diff --git ")) inHunk = false;
      else if (line.startsWith("@@")) inHunk = true;
      else if (!inHunk && line.startsWith("+++ ")) file = line.slice(4).replace(/^b\//u, "");
      else if (inHunk && line.startsWith("+")) addedLines.push({ file, line: line.slice(1) });
    }
    return { sha, authorEmail, committerEmail, message, addedLines };
  });
}

/** The addresses of the authors and committers of the commits that the remote's mainline holds. */
export function publishedAddresses(git: (...args: string[]) => string, name: string): Set<string> {
  const main = `refs/remotes/${name}/main`;
  if (git("for-each-ref", main) === "") throw new Error(`no main branch of ${name} is known here; run \`git fetch ${name}\``);
  return new Set(git("log", "--format=%ae%n%ce", main).split("\n").filter(Boolean));
}

/** The findings for what a push of `HEAD` would add to the remote. */
export function pushFindings(git: (...args: string[]) => string, name: string, home: string): string[] {
  return privateFindings(publishedCommits(git, name), home, publishedAddresses(git, name));
}

/** The commits that a push would publish for the first time, each with what it adds, a merge with what its author added. */
export function publishedCommits(git: (...args: string[]) => string, name: string): Commit[] {
  if (git("for-each-ref", `refs/remotes/${name}`) === "") throw new Error(`nothing of ${name} is known here; run \`git fetch ${name}\``);
  return parseCommits(git(
    "log", "--patch", "--root", "--diff-merges=remerge", "--no-ext-diff", "--no-textconv", "--no-color",
    "--format=%x01%H%x00%ae%x00%ce%x00%B%x00", "HEAD", "--not", `--remotes=${name}`,
  ));
}
