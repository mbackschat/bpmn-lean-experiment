import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { mePath } from "@bpmn-lean/platform-contracts";
import { Component, createElement, Fragment, lazy, Suspense } from "react";
import type { ComponentType, ReactNode } from "react";

import { readWhoeverIsSignedIn } from "./browser-fetch.ts";
import { NotAdmittedError } from "./page-person.ts";

class PartNotLoadedError extends Error {
  /** Has the part loaded anew when it is drawn next. */
  again: () => void = () => undefined;

  /** The message is for the person: a caller that shows its errors itself shows it as it is. */
  constructor(cause: unknown) {
    const [why, what] = cause instanceof NotAdmittedError
      ? [cause.message, "Try again once you are signed in."]
      : ["The connection failed, or the platform was updated after this page was opened.",
        "Try again. If that does not help, copy what you need and reload the page once the connection works."];
    super(`This part of the page could not be loaded. ${why} The rest of the page is still there. ${what}`, { cause });
    this.name = "PartNotLoadedError";
  }
}

/**
 * Loads a file of the page, and marks one that did not arrive, so that `LaterPart` can tell it from a fault in the part's own code.
 *
 * It asks the platform first. A browser may keep the failure of a file for as long as the page is open (whatwg/html#6768), so a file is
 * asked for only where it can arrive, and the answer says whether the sign-in is what ended.
 */
export async function partFile<T>(load: () => Promise<T>): Promise<T> {
  try {
    await readWhoeverIsSignedIn(mePath());
    return await load();
  } catch (cause) {
    throw new PartNotLoadedError(cause);
  }
}

/** A way to a file of the page that loads it once it is asked for, and asks the platform no more when it is there. */
export function laterFile<T>(load: () => Promise<T>): () => Promise<T> {
  let file: Promise<T> | undefined;
  return () => file ??= partFile(load).catch((error: unknown) => {
    file = undefined;
    throw error;
  });
}

/** A part of the page that `load` brings when it is first shown. It belongs into a `LaterPart`, which offers another try. */
export function laterPart<Props extends object>(load: () => Promise<ComponentType<Props>>): ComponentType<Props> {
  // React keeps the failure of a `lazy` part for good, so another try takes another one.
  const fresh = (): ComponentType<Props> => {
    const made = lazy(async () => {
      try {
        return { default: await partFile(load) };
      } catch (error) {
        if (error instanceof PartNotLoadedError) error.again = () => { if (part === made) part = fresh(); };
        throw error;
      }
    }) as unknown as ComponentType<Props>;
    return made;
  };
  let part = fresh();
  return (props) => createElement(part, props);
}

type LaterPartProps = Readonly<{
  loading: ReactNode;
  children: ReactNode;
  /** What `loading` and a failure stand in, where the part itself brings a way to leave it. */
  around?: (state: ReactNode) => ReactNode;
}>;

/**
 * The place of a part of the page whose file is loaded when it is first shown.
 *
 * An update of the server takes the files away that an open page still names. Only this part then says so: without a
 * boundary of its own the whole page would go, with everything a person had entered beside it. Any other error goes on to
 * the page's own boundary.
 */
export class LaterPart extends Component<LaterPartProps, Readonly<{ error: unknown }>> {
  override state: Readonly<{ error: unknown }> = { error: null };

  static getDerivedStateFromError(error: unknown): Readonly<{ error: unknown }> {
    return { error };
  }

  /** Who opens the part again asks for another try. */
  override componentWillUnmount(): void {
    if (this.state.error instanceof PartNotLoadedError) this.state.error.again();
  }

  override render(): ReactNode {
    const { error } = this.state;
    const { around = (state) => state, children, loading } = this.props;
    if (error === null) return createElement(Suspense, { fallback: around(loading) }, children);
    if (!(error instanceof PartNotLoadedError)) throw error;
    const again = (): void => {
      error.again();
      this.setState({ error: null });
    };
    return around(createElement(Fragment, null,
      createElement("p", { role: "alert" }, error.message),
      createElement(Button, { everyPress: true, variant: ButtonVariant.Secondary, onPress: again }, "Try again")));
  }
}
