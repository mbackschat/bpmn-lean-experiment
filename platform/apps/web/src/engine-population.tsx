import { useCallback, useRef, useState } from "react";

import type { PublicEnginePopulation } from "@bpmn-lean/platform-contracts";

import styles from "./failing-instances.module.css";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { LatestRequest } from "./latest-request.ts";

const heading = "The engine of this environment";

/** The last answer, `"unknown"` where it did not come, `null` before the first one. */
export type EnginePopulationView = PublicEnginePopulation | "unknown" | null;

/** Whether Temporal shows something else than the engine as the platform knows it, so that much of the page may be wrong. */
export function tellsForeignEngine(view: EnginePopulationView): boolean {
  if (view === null || view === "unknown" || view.look === "unanswered") return false;
  return view.look !== "same" || (view.known !== null && view.known.olderSince !== null);
}

/** Asks for the engine beside the incidents: neither reading waits for the other or fails with it. */
export function useEnginePopulation(api: Pick<IncidentOperationsApi, "readEnginePopulation">) {
  const [view, setView] = useState<EnginePopulationView>(null);
  const requests = useRef(new LatestRequest());
  const load = useCallback(async (): Promise<void> => {
    const generation = requests.current.begin();
    let next: EnginePopulationView;
    try {
      next = await api.readEnginePopulation();
    } catch {
      next = "unknown";
    }
    if (requests.current.isCurrent(generation)) setView(next);
  }, [api]);
  return { view, load };
}

/** Which engine the platform works with, and what is wrong where Temporal does not show that one. */
export function EnginePopulationSection({ view }: Readonly<{ view: EnginePopulationView }>) {
  if (view === null) return null;
  return (
    <section className={styles.failing} data-ui="engine-population" aria-label={heading}>
      <h3>{heading}</h3>
      {view === "unknown"
        ? <p role="status">Whether Temporal shows the engine that the platform works with is not known: the platform could not find out. Reload the page to ask again.</p>
        : <><Finding view={view} /><Address view={view} /></>}
    </section>
  );
}

function Finding({ view: { look, known } }: Readonly<{ view: PublicEnginePopulation }>) {
  switch (look) {
    case "other":
      return (
        <p role="alert">
          The Temporal server that the platform is connected to does not show the engine it worked with before, but another one. Check the
          address, the Namespace and the Task Queue. Until this is right, the platform cannot tell which instances are gone, and a new
          deployment or start goes to the wrong engine.
        </p>
      );
    case "absent":
      return known === null
        ? <p role="status">Temporal has no engine at this address yet. Check the address, the Namespace and the Task Queue. The engine Worker's command create-population makes a new one.</p>
        : (
          <p role="alert">
            This Temporal server does not have the engine that the platform worked with before. Check the address, the Namespace and the Task
            Queue first. If they are right, the server was emptied or replaced: stop here, make no new engine, and restore Temporal from its backup.
          </p>
        );
    case "ended":
      return known === null
        ? <p role="alert">The engine at this address has ended in Temporal, and nothing begins it again. Check the address, the Namespace and the Task Queue. If nothing was deployed yet, nothing is lost: choose another Task Queue for the platform and its engine Worker, and make a new engine there with create-population.</p>
        : <p role="alert">The engine at this address has ended in Temporal, and nothing begins it again. If the address, the Namespace or the Task Queue was changed, check that
        first. If it is right, restore Temporal from its backup.</p>;
    case "unanswered":
      return <p role="status">Temporal does not answer, or the connection lacks a right. {known === null ? "Which engine it has" : "Whether it still shows this engine"} is not known at the moment. Reload the page to ask again.</p>;
    case "same":
      return known === null || known.olderSince === null ? null : (
        <p role="alert">
          Temporal shows an older state of the engine than the platform saw at <Moment at={known.seenAt} />, noticed at <Moment at={known.olderSince} />.
          It was probably restored from a backup. The history of an instance that went on after that backup can be wrong. Do not deploy or
          start anything before it is clear which backup it was. If Temporal was put back on purpose, go on: this notice ends once the engine
          has passed that point.
        </p>
      );
  }
}

function Address({ view: { look, namespace, taskQueue, known } }: Readonly<{ view: PublicEnginePopulation }>) {
  return (
    <>
      <p>
        The platform looks for its engine in the Namespace <code>{namespace}</code> at the Task Queue <code>{taskQueue}</code>. It stays for
        good with the engine that takes the first deployed version.
      </p>
      {known === null ? null : (
        <p>
          {look === "same" ? "It found the engine that it has known since" : "The engine that it has known since"} <Moment at={known.recordedAt} />, whose
          Workflow runPopulationIngress has the first Run <code>{known.firstRunId}</code>{look === "same" ? "." : ", is the one it works with."}
          {" "}When the platform saw it last at its furthest, the present Run of that Workflow had begun at <Moment at={known.runStartedAt} />.
        </p>
      )}
    </>
  );
}

function Moment({ at }: Readonly<{ at: string }>) {
  return <time dateTime={at}>{new Date(at).toLocaleString()}</time>;
}
