import { Component, createElement, Suspense } from "react";
import type { ReactNode } from "react";

class PartNotLoadedError extends Error {
  constructor(cause: unknown) {
    super("A part of the page could not be loaded.", { cause });
    this.name = "PartNotLoadedError";
  }
}

/** Marks a file that did not arrive, so that `LaterPart` can tell it from a fault in the part's own code. */
export async function partFile<T>(file: Promise<T>): Promise<T> {
  try {
    return await file;
  } catch (cause) {
    throw new PartNotLoadedError(cause);
  }
}

type LaterPartProps = Readonly<{ loading: ReactNode; children: ReactNode }>;

/**
 * A part of the page whose file (`partFile`) is loaded when it is first shown.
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

  override render(): ReactNode {
    const { error } = this.state;
    if (error === null) return createElement(Suspense, { fallback: this.props.loading }, this.props.children);
    if (!(error instanceof PartNotLoadedError)) throw error;
    return createElement("p", { role: "alert" },
      "This part of the page could not be loaded. The connection failed, or the platform was updated after this page was opened. " +
      "Reload the page to get it. What you entered and did not submit is lost then, so submit or copy it first.");
  }
}
