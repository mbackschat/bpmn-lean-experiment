import type { ReactNode } from "react";

import styles from "./entry-mark.module.css";

/** Says with `children` of an entry that it may be over, since something was done with its instance after that was read, as where one answer of a parallel review ends the others. */
export function EntryMark({ mayBeOver, children }: Readonly<{ mayBeOver: true | undefined; children: ReactNode }>) {
  return mayBeOver === undefined ? null : <span className={styles.mark}>{children}</span>;
}

/** The same of a line that stands for `steps` in `instances` Process instances. */
export function LineMark({ steps, instances, mayBeOverInstances: marked }: Readonly<{ steps: number; instances: number; mayBeOverInstances: number | undefined }>) {
  const which = instances !== 1 ? `The steps in ${marked} of these Process instances` : steps === 1 ? "This step" : "These steps";
  return <EntryMark mayBeOver={marked === undefined ? undefined : true}>{`${which} may no longer be waiting for a Worker.`}</EntryMark>;
}
