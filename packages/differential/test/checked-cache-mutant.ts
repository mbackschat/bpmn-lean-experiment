/**
 * A mutant of the checked-cache build's kernel: one writer's upkeep of one index removed, so the check must flag it.
 * Loaded before the kernel (`node --import`) with `CHECKED_CACHE_MUTANT` naming the Lean field of the index, it serves
 * the built module of that writer with one stretch of its text replaced. The replaced text must occur exactly once, so
 * a kernel change that moves the writer fails the load instead of leaving a mutant that changes nothing.
 */
import { registerHooks } from "node:module";

type Mutant = Readonly<{ module: RegExp; writer: string; from: string; to: string }>;

/**
 * Each mutant drops one writer's upkeep of the index, an erase or, for a count, its increment: the writer still changes
 * the content, no longer its index. The reach reports' mutant drops every report, since in a closure the writers that
 * move a scope occurrence's reach entries come in pairs under one unit, so one writer's dropped report is masked by the
 * other's. The offer queue's mutant marks no reported scope occurrence's join slots again, so a slot refused once stays
 * out of the queue; its resume mutant marks none of a scope occurrence where a compensation run holds a resume.
 */
const mutants: Readonly<Record<string, Mutant>> = {
  "Kernel.State.tokensIn": {
    module: /\/packages\/kernel\/dist\/state\/removal\.js$/u, writer: "clearInside",
    from: "        tokensIn,\n        openItems: items.reduce(",
    to: "        tokensIn: journalled.tokensIn,\n        openItems: items.reduce(",
  },
  "Kernel.State.busyCount": {
    module: /\/packages\/kernel\/dist\/state\/removal\.js$/u, writer: "withoutRecord",
    from: "busyCount: record === null ? state.busyCount : busyUnmark(state.busyCount, occurrenceBusy(record)),",
    to: "busyCount: state.busyCount,",
  },
  "Kernel.State.offerRounds": {
    module: /\/packages\/kernel\/dist\/state\/summarized\.js$/u, writer: "offerCounted",
    from: "orderedGetD(state.offerRounds, base, compareUnitKey, 0) + 1,", to: "orderedGetD(state.offerRounds, base, compareUnitKey, 0),",
  },
  "Kernel.State.reachIn": {
    module: /\/packages\/kernel\/dist\/state\/removal\.js$/u, writer: "leaveScope",
    from: "reachIn: reachUnmark(cleared.reachIn, scopeReach(entry)),",
    to: "reachIn: cleared.reachIn,",
  },
  "Kernel.FeatureSlots.parkedIndex": {
    module: /\/packages\/kernel\/dist\/state\/summarized\.js$/u, writer: "unpark",
    from: "const parkedIndex = gone.reduce((index, waiting) => orderedErase(index, placeOfArrival(0, waiting.occurrence, waiting.flow, unitOf), compareParkedPlace), state.slots.parkedIndex);",
    to: "const parkedIndex = state.slots.parkedIndex;",
  },
  "Kernel.State.calledIn": {
    module: /\/packages\/kernel\/dist\/state\/removal\.js$/u, writer: "leaveScope",
    from: "calledIn: countUnmark(cleared.calledIn, left, compareInstanceName),",
    to: "calledIn: cleared.calledIn,",
  },
  "Kernel.State.owners": {
    module: /\/packages\/kernel\/dist\/state\/removal\.js$/u, writer: "leaveScope",
    from: "owners: ownersDrop(cleared.owners, scope, entry?.occurrence ?? null),",
    to: "owners: cleared.owners,",
  },
  "Kernel.State.attached": {
    module: /\/packages\/kernel\/dist\/state\/busy\.js$/u, writer: "itemIndexesMoved",
    from: "const attached = itemsDrop(indexes.attached, key, old?.attachedTo ?? null, compareOccurrenceId);",
    to: "const attached = indexes.attached;",
  },
  "Kernel.State.elements": {
    module: /\/packages\/kernel\/dist\/state\/busy\.js$/u, writer: "itemIndexesMoved",
    from: "const elements = itemsDrop(indexes.elements, key, old === undefined ? null : itemByElement(old), compareStrings);",
    to: "const elements = indexes.elements;",
  },
  "Kernel.MultiInstanceRecord.begun": {
    module: /\/packages\/kernel\/dist\/state\/slots\.js$/u, writer: "runBeginAt",
    from: "begun: run.begun + 1,", to: "begun: run.begun,",
  },
  "Kernel.MultiInstanceRecord.completed": {
    module: /\/packages\/kernel\/dist\/state\/slots\.js$/u, writer: "runFill",
    from: "completed: run.completed + 1,", to: "completed: run.completed,",
  },
  "Kernel.MultiInstanceRecord.active": {
    module: /\/packages\/kernel\/dist\/state\/slots\.js$/u, writer: "runFill",
    from: "active: scope === null ? run.active : activeDrop(run.active, scope, index),", to: "active: run.active,",
  },
  "Kernel.Compensations.holders": {
    module: /\/packages\/kernel\/dist\/state\/slots\.js$/u, writer: "compensationsRemoveRun",
    from: "holders: holdersUnmark(compensation.holders, key, runContexts(erased)),",
    to: "holders: compensation.holders,",
  },
  "Kernel.Compensations.resumes": {
    module: /\/packages\/kernel\/dist\/state\/slots\.js$/u, writer: "compensationsRemoveRun",
    from: "resumes: reachUnmark(compensation.resumes, runReach(erased)),",
    to: "resumes: compensation.resumes,",
  },
  "Kernel.State.reporting": {
    module: /\/packages\/kernel\/dist\/state\.js$/u, writer: "reachReported",
    from: "    if (state.slots.parked === null)\n        return list;\n", to: "    return list;\n",
  },
  "Kernel.Step.reofferIndexed": {
    module: /\/packages\/kernel\/dist\/step\/offer-queue\.js$/u, writer: "offerQueueMarkReported",
    from: "    return pending === queue.pending ? queue : { ...queue, pending };\n",
    to: "    return queue;\n",
  },
  "Kernel.Step.OfferQueue.markReported": {
    module: /\/packages\/kernel\/dist\/step\/offer-queue\.js$/u, writer: "offerQueueMarkReported",
    from: "    if (before.slots.compensation.resumes !== null) {\n        for (const [scope] of orderedEntries(before.slots.compensation.resumes))\n            scopes = { scope, rest: scopes };\n    }\n    if (state.slots.compensation.resumes !== null) {\n        for (const [scope] of orderedEntries(state.slots.compensation.resumes))\n            scopes = { scope, rest: scopes };\n    }\n",
    to: "",
  },
  "Kernel.Compensations.triggers": {
    module: /\/packages\/kernel\/dist\/state\/slots\.js$/u, writer: "compensationsRemoveRun",
    from: "triggers: countUnmark(compensation.triggers, [key.trigger.processInstanceId], compareInstanceName),",
    to: "triggers: compensation.triggers,",
  },
};

const name = process.env["CHECKED_CACHE_MUTANT"] ?? "";
const mutant = mutants[name];
if (mutant === undefined) throw new Error(`no checked-cache mutant for index ${JSON.stringify(name)}`);

registerHooks({
  load(url, context, nextLoad) {
    const loaded = nextLoad(url, context);
    if (!mutant.module.test(url)) return loaded;
    const text = typeof loaded.source === "string" ? loaded.source : new TextDecoder().decode(loaded.source);
    const occurrences = text.split(mutant.from).length - 1;
    if (occurrences !== 1) {
      throw new Error(`the ${mutant.writer} mutant of ${name} matches ${String(occurrences)} places in ${url}, not one`);
    }
    return { ...loaded, source: text.replace(mutant.from, () => mutant.to) };
  },
});
