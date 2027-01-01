import { decodePublicMe, mePath, SignInKind } from "@bpmn-lean/platform-contracts";
import type { PublicMe } from "@bpmn-lean/platform-contracts";
import { useEffect, useState } from "react";

import { readWhoeverIsSignedIn } from "./browser-fetch.ts";
import { pagePerson } from "./page-person.ts";
import type { PagePerson } from "./page-person.ts";
import { readAgainAfterMs, readAgainWhileSeen } from "./read-again.ts";

async function readSignedInPerson(origin: string): Promise<PublicMe> {
  const answer = await readWhoeverIsSignedIn(new URL(mePath(), origin), { headers: { accept: "application/json" } });
  // Read to its end in any case, or the limit of silence goes on for it.
  const told: unknown = await answer.json();
  if (answer.status !== 200) throw new Error(`The platform did not say who is signed in (${String(answer.status)}).`);
  const me = decodePublicMe(told);
  pagePerson.signsIn(me.signIn.kind);
  return me;
}

/**
 * As whom the platform takes this page, `null` until it has said so.
 *
 * It is asked again whenever the person comes back to the page, since they may have signed in, out or as somebody else in another tab
 * meanwhile. Of a page that another person's sign-in stopped, only this reading still goes, which takes it on once the first one is back.
 */
export function useSignedInPerson(origin: string): PublicMe | null {
  const [me, setMe] = useState<PublicMe | null>(null);
  const isKnown = me !== null;
  useEffect(() => {
    let isOver = false;
    // `pagePerson` learns from the answer why nobody can be told, and the parts of the page tell a server that is away.
    const read = async (): Promise<void> => {
      const told = await readSignedInPerson(origin).catch(() => null);
      if (!isOver && told !== null) setMe(told);
    };
    if (!isKnown) void read();
    const end = readAgainWhileSeen(document, isKnown ? null : readAgainAfterMs.quiet, read);
    return () => {
      isOver = true;
      end();
    };
  }, [isKnown, origin]);
  return me;
}

/** The page as the browser shows it, as far as it is asked here. */
type ShownPage = Pick<EventTarget, "addEventListener"> & Readonly<{ document: Readonly<{ body: { hidden: boolean | string } }>; location: Readonly<{ reload: () => void }> }>;

/**
 * "Back" after signing out can show the page from the browser's memory, with all that its person saw. Unless everybody is the one person,
 * it hides itself when it is left, so that the browser remembers it so, and is loaded anew when it is shown again, which leads to the
 * sign-in or to the page of whoever is signed in by now.
 */
export function loadAnewWhenShownAgain(page: ShownPage, person: PagePerson = pagePerson): void {
  const isForOnePerson = (): boolean => person.state().signIn !== SignInKind.SingleUser;
  page.addEventListener("pagehide", () => { if (isForOnePerson()) page.document.body.hidden = true; });
  page.addEventListener("pageshow", (event) => {
    if ((event as Event & Readonly<{ persisted?: boolean }>).persisted !== true || !isForOnePerson()) return;
    page.document.body.hidden = true;
    page.location.reload();
  });
}
