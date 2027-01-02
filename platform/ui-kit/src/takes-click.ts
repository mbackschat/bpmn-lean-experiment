/** Two presses that the browser does not count as a pair still are one where the second follows this closely. */
const pairMs = 500;

/** The smallest width of a target (WCAG 2.2, success criterion 2.5.8): a tap this near the last one was not aimed elsewhere. */
const pairPx = 24;

type Click = Readonly<{
  detail: number;
  timeStamp: number;
  clientX?: number;
  clientY?: number;
  currentTarget?: unknown;
  /** The browser's event, which says what pointed. */
  nativeEvent?: object;
}>;

type Press = Readonly<{ at: number; x: number; y: number; button: unknown }>;
let previous: Press | undefined;
/** The click that the window has noted last, with the press before it: the window hears a click before its button does. */
let heard: Readonly<{ event: object; before: Press | undefined }> | undefined;
let isKeyRepeating = false;

const pressOf = (click: Click, button: unknown): Press => ({ at: click.timeStamp, x: click.clientX ?? 0, y: click.clientY ?? 0, button });

/**
 * Notes what the next press follows: whether the key that is down is one that the browser repeats by itself while it is held, and
 * every tap of a finger or a pen, also on what is outside this rule.
 */
export function watchPresses(page: EventTarget): void {
  page.addEventListener("keydown", (event) => { isKeyRepeating = (event as Event & Readonly<{ repeat?: boolean }>).repeat === true; }, true);
  const released = (): void => { isKeyRepeating = false; };
  page.addEventListener("keyup", released, true);
  // Where the window loses the focus or the page is put out of sight while a key is down, the key may go up unheard. Not in the
  // capture phase: there the window would also hear each element lose the focus.
  page.addEventListener("blur", released);
  page.addEventListener("visibilitychange", released);
  page.addEventListener("click", (event) => {
    const click = event as Event & Click & Readonly<{ pointerType?: string }>;
    // Not a mouse, which the browser's count serves, and not a key's click: some systems send one on the key's way down, and the
    // button tells the same press only at its release.
    if (!(click.detail > 0) || click.pointerType === "mouse") return;
    heard = { event, before: previous };
    previous = pressOf(click, event.target);
  }, true);
}

// On the window, which hears a key before the document, where the button library makes its click of a released key, and a click
// before its button does.
if (typeof globalThis.window?.addEventListener === "function") watchPresses(globalThis.window);

/**
 * Whether a press on a button that acts at once is taken. Every one is, whatever moved before it, but the second or a later one of
 * a quick pair, on whichever button it lands, since the first can have moved another button under it.
 *
 * A mouse goes by the browser's count alone, which follows the person's own double-click setting. A key has no count, and two taps
 * of a finger or a pen can be counted singly: for these a press within half a second of the last one is its second where it is on
 * the same button, or, for a tap, beside it. A press that a held key repeats is not taken either.
 */
export function takesClick(click: Click): boolean {
  const last = heard !== undefined && heard.event === click.nativeEvent ? heard.before : previous;
  // Also a press that is not taken is the one that the next follows.
  const press = pressOf(click, click.currentTarget);
  previous = press;
  if (click.detail > 1 || (click.detail === 0 && isKeyRepeating)) return false;
  if ((click.nativeEvent as Readonly<{ pointerType?: string }> | undefined)?.pointerType === "mouse") return true;
  if (last === undefined || !(press.at - last.at < pairMs)) return true;
  if (press.button !== undefined && press.button === last.button) return false;
  return click.detail === 0 || Math.hypot(press.x - last.x, press.y - last.y) > pairPx;
}

/**
 * The `onClick` of a button that submits a form: a click that is not taken is prevented, and so sends no form.
 *
 * A key's click goes past the rule, since the browser sends the form for Enter before the button library tells the click, and the
 * library tells one press of the space bar twice, of which the rule would drop the telling that sends the form.
 */
export function submitIfTaken(click: Click & Readonly<{ preventDefault: () => void }>): void {
  if (click.detail > 0 && !takesClick(click)) click.preventDefault();
}
