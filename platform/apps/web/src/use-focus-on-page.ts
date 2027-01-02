import { useEffect, useRef } from "react";
import type { RefObject } from "react";

/** The heading of a list, which gets the focus when another page of it is shown: the button that led there stands below the tasks, or is gone with them. */
export function useFocusOnPage(after: string | undefined): RefObject<HTMLHeadingElement | null> {
  const heading = useRef<HTMLHeadingElement>(null);
  const shown = useRef(after);
  useEffect(() => {
    if (after === shown.current) return;
    shown.current = after;
    heading.current?.focus();
  }, [after]);
  return heading;
}
