import styles from "./entry-mark.module.css";

/** Says of an entry that something was done with its instance after that was read, as where one answer of a parallel review ends the others. */
export function EntryMark({ mayBeOver }: Readonly<{ mayBeOver: true | undefined }>) {
  return mayBeOver === undefined ? null : <span className={styles.mark}>Something was done in this Process instance since this was read, so this may be over.</span>;
}

/** The same of a line that stands for the steps of `instances` Process instances. */
export function LineMark({ instances, mayBeOverInstances: marked }: Readonly<{ instances: number; mayBeOverInstances: number | undefined }>) {
  if (marked === undefined) return null;
  return instances === 1 ? <EntryMark mayBeOver /> : (
    <span className={styles.mark}>{`Something was done in ${marked} of these Process instances since ${marked === 1 ? "it was read, so its" : "they were read, so their"} steps may be over.`}</span>
  );
}
