/** What a list lacks because the platform cannot read its record of it, which the server's log names. A person looking for one must not take it for one that never was. */
export function UnnamedEntries({ count, one, many, children }: Readonly<{ count: number | undefined; one: string; many: string; children?: string }>) {
  if (count === undefined) return null;
  return (
    <p role="alert">
      {count === 1 ? `1 ${one} is missing here, because the platform cannot read its record.` : `${count.toLocaleString("en")} ${many} are missing here, because the platform cannot read their records.`}
      {children === undefined ? null : ` ${children}`} Tell whoever runs the platform: the log of the platform server names what is missing.
    </p>
  );
}
