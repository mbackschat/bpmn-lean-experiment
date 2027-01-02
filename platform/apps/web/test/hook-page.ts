import { createElement } from "react";
import { flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import { renderToStaticMarkup } from "react-dom/server";
import type { ReactElement } from "react";
import type { Container } from "react-dom/client";
import type { TestContext } from "node:test";

// A request is sent only after the digest of its values, which another thread computes: no count of turns and no time waits for that.
let digests = 0;
const digest = globalThis.crypto.subtle.digest.bind(globalThis.crypto.subtle);
globalThis.crypto.subtle.digest = async (...asked) => {
  digests += 1;
  try {
    return await digest(...asked);
  } finally {
    digests -= 1;
  }
};

/** Lets every answer already given arrive, also a digest that is still being computed. */
export async function settled(): Promise<void> {
  for (let turn = 0; turn < 5; turn = digests > 0 ? 0 : turn + 1) await new Promise(setImmediate);
}

// All of a browser that React asks for before it draws an element; set here, since React decides at its import whether it is in one.
Object.assign(globalThis, { window: { event: undefined, HTMLIFrameElement: class {} } });

/** The tab of a browser, seen at first, that `look` goes to another one from and comes back to. It is gone after the test `t`, in which chance adds nothing to a pause. */
export function visibleBrowser(t: TestContext) {
  t.mock.method(Math, "random", () => 0);
  const listeners = new Set<() => void>();
  const tab = {
    visibilityState: "visible",
    addEventListener: (type: string, listener: () => void) => { if (type === "visibilitychange") listeners.add(listener); },
    removeEventListener: (_type: string, listener: () => void) => { listeners.delete(listener); },
  };
  Object.assign(globalThis, { document: tab });
  t.after(() => { Reflect.deleteProperty(globalThis, "document"); });
  return {
    /** Draws markup as a server does: a component that finds a document asks for more of a browser than there is here. */
    markup: (element: ReactElement): string => {
      Reflect.deleteProperty(globalThis, "document");
      try {
        return renderToStaticMarkup(element);
      } finally {
        Object.assign(globalThis, { document: tab });
      }
    },
    look: (isSeen: boolean): void => {
      tab.visibilityState = isSeen ? "visible" : "hidden";
      for (const listener of [...listeners]) listener();
    },
  };
}

/** Runs `hook` in React itself, on a page that draws nothing and so needs no more of a browser than the root's events. */
export function pageOf<Result>(hook: () => Result, around: (page: ReactElement) => ReactElement = (page) => page) {
  const document = { nodeType: 9, addEventListener: () => undefined, activeElement: null, body: null };
  const container = { nodeType: 1, nodeName: "DIV", tagName: "DIV", namespaceURI: "http://www.w3.org/1999/xhtml", ownerDocument: document, addEventListener: () => undefined };
  const root = createRoot(container as unknown as Container);
  let result!: Result;
  function Page() {
    result = hook();
    return null;
  }
  const draw = (): void => { flushSync(() => { root.render(around(createElement(Page))); }); };
  draw();
  return {
    get result() { return result; },
    draw,
    /** Lets every answer already given arrive, and React draw what the hook itself changed. A test that changes what the hook is given calls `draw`. */
    settle: settled,
    leave: (): void => { flushSync(() => { root.unmount(); }); },
  };
}
