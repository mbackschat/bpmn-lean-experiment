import {
  createColumnHelper,
  tableFeatures,
  useTable,
} from "@tanstack/react-table";
import type { RowData } from "@tanstack/react-table";
import type { ReactNode } from "react";
import { Fragment, useId, useState } from "react";
import { Button, ButtonVariant } from "./button.js";

import styles from "./data-table.module.css";

const features = tableFeatures({});

export type DataTableColumn<Row extends RowData> = Readonly<{
  cardWidth?: DataTableCardWidth;
  id: string;
  header: ReactNode;
  responsiveLabel: string;
  cell: (row: Row) => ReactNode;
}>;

export enum DataTableCardWidth {
  Half = "half",
  Full = "full",
}

export enum DataTableResponsiveMode {
  Cards = "cards",
  None = "none",
}

export type DataTableProps<Row extends RowData> = Readonly<{
  "aria-label": string;
  rows: readonly Row[];
  columns: readonly DataTableColumn<Row>[];
  rowId: (row: Row) => string;
  responsiveMode?: DataTableResponsiveMode;
  rowDetails?: Readonly<{ title: string; content: (row: Row) => ReactNode }>;
}>;

/** Native table semantics backed by TanStack's headless row and cell model. */
export function DataTable<Row extends RowData>({
  "aria-label": ariaLabel,
  rows,
  columns,
  rowId,
  responsiveMode = DataTableResponsiveMode.None,
  rowDetails,
}: DataTableProps<Row>) {
  const detailsPrefix = useId();
  const [expanded, setExpanded] = useState<ReadonlySet<string>>(() => new Set());
  const helper = createColumnHelper<typeof features, Row>();
  const table = useTable({
    features,
    data: [...rows],
    columns: columns.map((column) => helper.display({
      id: column.id,
    })),
    getRowId: rowId,
  });
  return (
    <div
      className={styles.collection!}
      data-responsive={responsiveMode}
      data-ui="data-table-collection"
    >
      <table className={styles.table!} data-ui="data-table" aria-label={ariaLabel}>
        <thead>
          {table.getHeaderGroups().map((group) => (
            <tr key={group.id}>
              {group.headers.map((header) => (
                <th key={header.id} scope="col">
                  {header.isPlaceholder
                    ? null
                    : columns.find(({ id }) => id === header.column.id)!.header}
                </th>
              ))}
              {rowDetails === undefined ? null : <th scope="col">{rowDetails.title}</th>}
            </tr>
          ))}
        </thead>
        <tbody>
          {table.getRowModel().rows.map((row) => {
            const isExpanded = rowDetails !== undefined && expanded.has(row.id);
            const detailsId = `${detailsPrefix}-${encodeURIComponent(row.id)}`;
            return <Fragment key={row.id}>
              <tr data-expanded={isExpanded || undefined}>
                {row.getAllCells().map((cell) => (
                  <td
                    key={cell.id}
                    data-card-width={columns.find(({ id }) => id === cell.column.id)!
                      .cardWidth ?? DataTableCardWidth.Half}
                    data-label={columns.find(({ id }) => id === cell.column.id)!
                      .responsiveLabel}
                  >
                    {/* Render callbacks are not component types: invoking them keeps controls mounted across updates (ui-quality.spec.ts focus-return regression). */}
                    {columns.find(({ id }) => id === cell.column.id)!.cell(row.original)}
                  </td>
                ))}
                {rowDetails === undefined ? null : <td data-label={rowDetails.title}>
                  <Button everyPress variant={ButtonVariant.Secondary} aria-expanded={isExpanded}
                    {...(isExpanded ? { "aria-controls": detailsId } : {})}
                    onPress={() => setExpanded((current) => {
                      const next = new Set(current);
                      if (next.has(row.id)) next.delete(row.id);
                      else next.add(row.id);
                      return next;
                    })}>
                    {isExpanded ? "Hide" : "Show"} {rowDetails.title}
                  </Button>
                </td>}
              </tr>
              {isExpanded && rowDetails !== undefined ? <tr data-ui="data-table-details">
                <td colSpan={columns.length + 1}>
                  <div id={detailsId} className={styles.details} role="region" aria-label={`${rowDetails.title} for ${row.id}`}>
                    {rowDetails.content(row.original)}
                  </div>
                </td>
              </tr> : null}
            </Fragment>;
          })}
        </tbody>
      </table>
    </div>
  );
}
