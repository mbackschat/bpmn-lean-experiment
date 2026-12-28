import { createElement } from "react";
import { flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import type { Container } from "react-dom/client";

// All of a browser that React asks for before it draws an element; set here, since React decides at its import whether it is in one.
Object.assign(globalThis, { window: { event: undefined, HTMLIFrameElement: class {} } });

/** Runs `hook` in React itself, on a page that draws nothing and so needs no more of a browser than the root's events. */
export function pageOf<Result>(hook: () => Result) {
  const document = { nodeType: 9, addEventListener: () => undefined, activeElement: null, body: null };
  const container = { nodeType: 1, nodeName: "DIV", tagName: "DIV", namespaceURI: "http://www.w3.org/1999/xhtml", ownerDocument: document, addEventListener: () => undefined };
  const root = createRoot(container as unknown as Container);
  let result!: Result;
  function Page() {
    result = hook();
    return null;
  }
  const draw = (): void => { flushSync(() => { root.render(createElement(Page)); }); };
  draw();
  return {
    get result() { return result; },
    draw,
    /** Lets every answer already given arrive, and draws what it changed. */
    settle: async (): Promise<void> => {
      for (let turn = 0; turn < 5; turn += 1) await new Promise(setImmediate);
      draw();
    },
    leave: (): void => { flushSync(() => { root.unmount(); }); },
  };
}
