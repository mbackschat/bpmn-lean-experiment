import { Activity, useEffect, useRef, useState, useSyncExternalStore } from "react";
import type { ReactNode } from "react";
import type { PublicMe } from "@bpmn-lean/platform-contracts";

import styles from "./app-shell.module.css";
import { otherWebBuild } from "./browser-fetch.ts";
import { SignInHindranceKind, pagePerson } from "./page-person.ts";
import type { PagePersonState } from "./page-person.ts";
import { owedFocus, queueFocus } from "./queued-focus.ts";
import type { FocusOwed } from "./queued-focus.ts";

export const AppWorkspace = {
  Work: "work",
  Definitions: "definitions",
  Operations: "operations",
  About: "about",
} as const;

export type AppWorkspace = typeof AppWorkspace[keyof typeof AppWorkspace];

export type AppShellProps = Readonly<{
  activeWorkspace: AppWorkspace;
  about: ReactNode;
  definitions: ReactNode;
  onNavigate: (workspace: AppWorkspace) => void;
  navigationHref: (workspace: AppWorkspace) => string;
  homeHref: string;
  onHome: () => void;
  operations: ReactNode;
  /** As whom the platform takes the page, `null` while it has not said so. */
  signedIn: PublicMe | null;
  work: ReactNode;
}>;

const workspaceDetails: ReadonlyArray<Readonly<{
  id: AppWorkspace;
  label: string;
  heading: string;
  summary: string;
}>> = [{
  id: AppWorkspace.Work,
  label: "Work",
  heading: "Work",
  summary: "Find, claim, and complete the work currently available to you.",
}, {
  id: AppWorkspace.Definitions,
  label: "Definitions",
  heading: "Definitions",
  summary: "Deploy BPMN, inspect retained versions, and operate one exact definition.",
}, {
  id: AppWorkspace.Operations,
  label: "Operations",
  heading: "Operations",
  summary: "Search Process instances, resolve current incidents, and review platform actions.",
}, {
  id: AppWorkspace.About,
  label: "About",
  heading: "About",
  summary: "Check this build's version, executable BPMN surface, and exact evidence boundaries.",
}];

export function AppShell({
  activeWorkspace,
  about,
  definitions,
  onNavigate,
  navigationHref,
  homeHref,
  onHome,
  operations,
  signedIn,
  work,
}: AppShellProps) {
  const pageHeading = useRef<HTMLHeadingElement>(null);
  const focusOwed = useRef<FocusOwed | null>(null);
  const previousWorkspace = useRef(activeWorkspace);
  const [visited, setVisited] = useState<ReadonlySet<AppWorkspace>>(() => new Set([activeWorkspace]));
  const updated = useSyncExternalStore(otherWebBuild.watch, otherWebBuild.seen, otherWebBuild.seen);
  const person = useSyncExternalStore(pagePerson.watch, pagePerson.state, pagePerson.state);
  const active = workspaceDetails.find(({ id }) => id === activeWorkspace);
  if (active === undefined) throw new Error("Unknown application workspace.");
  useEffect(() => {
    setVisited((current) => current.has(activeWorkspace) ? current : new Set([...current, activeWorkspace]));
    if (previousWorkspace.current === activeWorkspace) return;
    previousWorkspace.current = activeWorkspace;
    focusOwed.current = owedFocus();
    queueFocus(pageHeading.current, focusOwed);
  }, [activeWorkspace]);
  return (
    <div className={styles.shell}>
      <aside className={styles.sidebar}>
        <a className={styles.brand} href={homeHref} aria-label="BPMN Lean home"
          onClick={(event) => {
            if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
            event.preventDefault();
            onHome();
          }}>
          <span className={styles.brandMark} aria-hidden="true">BL</span>
          <div>
            <strong>BPMN Lean</strong>
            <span>Platform</span>
          </div>
        </a>
        <nav className={styles.navigation} aria-label="Primary navigation">
          {workspaceDetails.map(({ id, label }) => (
            <a key={id} className={styles.navigationLink} href={navigationHref(id)}
              {...(id === activeWorkspace ? { "aria-current": "page" } : {})}
              onClick={(event) => {
                if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
                event.preventDefault();
                onNavigate(id);
              }}>{label}</a>
          ))}
        </nav>
        <div className={styles.identity}>{signedIn === null ? null : <Identity me={signedIn} />}</div>
      </aside>
      <main className={styles.content}>
        {/* The region stands before the line comes, or a screen reader may not tell it. It is no status, so that the page has no empty
            one beside the statuses of what it shows, and the line in it is none, which could be told twice. */}
        <div className={styles.updated} aria-live="polite"><SignInNotice state={person} signInHref={homeHref} />{updated
          ? <p>The platform was updated. Reloading this page loses what you entered and what it knows of actions whose outcome is open. If a start or a Message got no answer, send the same values again after the reload to learn what became of it, unless your browser lets the page store nothing. Copy what you need, then reload the page.</p>
          : null}</div>
        {/* A line that goes is not told by itself. */}
        <p className={styles.again} aria-live="polite">{person.isBack ? "You are signed in again. What you entered is still here." : null}</p>
        <header className={styles.header}>
          <h1 ref={pageHeading} tabIndex={-1}>{active.heading}</h1>
          <p>{active.summary}</p>
        </header>
        <div className={styles.workspace}>
          {workspaceDetails.filter(({ id }) => visited.has(id) || id === activeWorkspace).map(({ id }) => (
            <Activity key={id} mode={id === activeWorkspace ? "visible" : "hidden"}>
              <div>{workspaceContent(id, { about, definitions, operations, work })}</div>
            </Activity>
          ))}
        </div>
      </main>
    </div>
  );
}

/** As whom the platform takes whoever uses the page, and the way out where there is one. */
function Identity({ me: { person, signIn } }: Readonly<{ me: PublicMe }>) {
  switch (signIn.kind) {
    case "singleUser":
      return <p>Everyone who opens this page acts as <strong>{person}</strong>.</p>;
    case "gateway":
      return <>
        <p>Signed in as <strong>{person}</strong></p>
        {signIn.signOutUrl === undefined ? null : <p><a href={signIn.signOutUrl}>Sign out</a></p>}
      </>;
  }
}

/**
 * Why the platform takes nothing from the page at the moment. The page itself stays as it is, so that nothing typed is lost, and a new
 * tab is how somebody signs in beside it: the gateway stands in front of that page too, and both tabs share its sign-in.
 */
function SignInNotice({ state: { person, hindrance }, signInHref }: Readonly<{ state: PagePersonState; signInHref: string }>) {
  const goOn = <><a href={signInHref} target="_blank" rel="noopener">Sign in in a new tab</a>, then come back to this one and go on.</>;
  switch (hindrance?.kind) {
    case undefined:
      return null;
    case SignInHindranceKind.Ended:
      return <p>Your sign-in has ended. What you entered is still here. {goOn}</p>;
    case SignInHindranceKind.OtherPerson:
      return <p>
        <strong>{nameOf(hindrance.person)}</strong> is signed in now, but this page was opened for <strong>{nameOf(person ?? "")}</strong>. It sends nothing any more, so that nothing is done under the wrong name.
        {" "}What was entered is still here. Copy what you need, then reload the page. Or sign in as {nameOf(person ?? "")} again in another tab, then come back to this one.
      </p>;
    case SignInHindranceKind.NotNamed:
      return <p>{hindrance.message} What you entered is still here. {goOn}</p>;
  }
}

/** The name that `personHeaderValue` wrote. */
function nameOf(person: string): string {
  try {
    return decodeURIComponent(person);
  } catch {
    return person;
  }
}

function workspaceContent(
  workspace: AppWorkspace,
  content: Readonly<{
    about: ReactNode;
    definitions: ReactNode;
    operations: ReactNode;
    work: ReactNode;
  }>,
): ReactNode {
  switch (workspace) {
    case AppWorkspace.Work:
      return content.work;
    case AppWorkspace.Definitions:
      return content.definitions;
    case AppWorkspace.Operations:
      return content.operations;
    case AppWorkspace.About:
      return content.about;
  }
}
