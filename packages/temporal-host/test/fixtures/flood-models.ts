/** The models of the trial's hosted tests, which are tried on the stand-in first. */
import { asyncBefore, flows, model, service, timer, user } from "./service-tasks.ts";

export const range = (count: number): readonly string[] => Array.from({ length: count }, (_, index) => String(index));
export const step = (id: string): string => asyncBefore(`<bpmn:manualTask id="${id}"/>`);
export const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
const splits = (id: string): string => `<bpmn:parallelGateway id="${id}"/>`;
const joins = (id: string): string => `<bpmn:exclusiveGateway id="${id}"/>`;
const boundary = (id: string, when: string, cancels = false): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="${String(cancels)}"><bpmn:timerEventDefinition id="${id}D">${when}</bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
export const reminds = (id: string, cycle: string): string => boundary(id, `<bpmn:timeCycle>${cycle}</bpmn:timeCycle>`);
const deadline = (seconds: number): string => boundary("Deadline", `<bpmn:timeDuration>PT${String(seconds)}S</bpmn:timeDuration>`, true);
export const along = (...lines: readonly (readonly string[])[]): string => flows(...lines.flatMap((line) => line.slice(1).map((to, index) => [line[index]!, to] as const)));
export const pauses = (id: string, seconds: number): string => `<bpmn:intermediateCatchEvent id="${id}">${timer(`PT${String(seconds)}S`)}</bpmn:intermediateCatchEvent>`;

/** A reminder every `every` seconds with a Timer of `seconds` behind each date, and a deadline after `due` seconds. */
export const crowded = (every: number, seconds: number, due: number) => model(user("U"), reminds("Tick", `R/PT${String(every)}S`), pauses("Wait", seconds), end("End2"), deadline(due), user("Late"),
  along(["Start", "U", "End"], ["Tick", "Wait", "End2"], ["Deadline", "Late", "End"]));
/** 61 tokens that look again every `again` seconds beside a reminder that opens two Timers. */
export const looped = (every: number, again: number, due: number) => model(splits("Split"), user("U"), reminds("Tick", `R/PT${String(every)}S`), splits("Both"), pauses("One", 300), pauses("Two", 300), end("End2"), deadline(due), user("Late"),
  ...range(61).map((n) => joins(`X${n}`) + pauses(`Again${n}`, again)),
  along(["Start", "Split", "U", "End"], ["Tick", "Both", "One", "End2"], ["Both", "Two", "End2"], ["Deadline", "Late", "End"], ...range(61).map((n) => ["Split", `X${n}`, `Again${n}`, `X${n}`])));
/** A person's completion of `Q` leads through the step `A`, as the dates do, each of which opens two Timers behind it. */
export const shared = (dates: number, every: number) => model(splits("Split"), user("U"), reminds("Tick", `R${String(dates)}/PT${String(every)}S`), joins("Join"), step("A"), splits("Both"), pauses("One", 40), pauses("Two", 50), end("End2"), user("Q"),
  along(["Start", "Split", "U", "End"], ["Tick", "Join", "A", "Both", "One", "End2"], ["Both", "Two", "End2"], ["Split", "Q", "Join"]));
/** Ordinary parallel work behind `Q`: `V…` stand at its end. */
export const wide = {
  "60 tasks with a step before each": () => model(user("Q"), splits("Split"), ...range(60).map((n) => step(`A${n}`) + user(`V${n}`)), along(["Start", "Q", "Split"], ...range(60).map((n) => ["Split", `A${n}`, `V${n}`, "End"]))),
  "30 tokens with five steps each": () => model(user("Q"), splits("Split"), ...range(30).map((n) => range(5).map((of) => step(`A${n}x${of}`)).join("") + user(`V${n}`)),
    along(["Start", "Q", "Split"], ...range(30).map((n) => ["Split", ...range(5).map((of) => `A${n}x${of}`), `V${n}`, "End"]))),
  "30 services with a step behind each": () => model(user("Q"), splits("Split"), ...range(30).map((n) => service(`C${n}`) + step(`A${n}`) + user(`V${n}`)), along(["Start", "Q", "Split"], ...range(30).map((n) => ["Split", `C${n}`, `A${n}`, `V${n}`, "End"]))),
};
/** Reminders of `U` with `dates` dates each, and what each leads to. */
export const missed = (count: number, dates: number, every: number, seconds: number | null) => model(user("U"), end("End2"),
  ...range(count).flatMap((n) => [reminds(`Tick${n}`, `R${String(dates)}/PT${String(every)}S`), seconds === null ? step(`Then${n}`) : pauses(`Then${n}`, seconds)]),
  along(["Start", "U", "End"], ...range(count).map((n) => [`Tick${n}`, `Then${n}`, "End2"])));

/** A reminder each second with a Timer of `seconds` behind each date, beside a person who completes `Q` again and again and whose next step is a Timer of two seconds. */
export const beside = (seconds: number) => model(splits("Split"), user("U"), reminds("Tick", "R/PT1S"), pauses("Wait", seconds), end("End2"), joins("Again"), user("Q"), pauses("After", 2),
  along(["Start", "Split", "U", "End"], ["Tick", "Wait", "End2"], ["Split", "Again", "Q", "After", "Again"]));
/** 52 Timers of an hour, one that opens ten more at 6 s, and one that ends after 40 s. */
const longWaits = { elements: [user("UX"), `<bpmn:boundaryEvent id="X" attachedToRef="UX" cancelActivity="false"><bpmn:timerEventDefinition id="XD"><bpmn:timeDuration>PT6S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:boundaryEvent>`,
  splits("FanX"), pauses("Soon", 40), end("End2"), ...range(10).map((n) => pauses(`Further${n}`, 3_600)), ...range(52).map((n) => pauses(`Long${n}`, 3_600))].join(""),
lines: [["Split", "UX", "End"], ["X", "FanX"], ["Split", "Soon", "End2"], ...range(10).map((n) => ["FanX", `Further${n}`, "End2"]), ...range(52).map((n) => ["Split", `Long${n}`, "End2"])] };
/** A gateway whose dates are 5 and 8 s after the start, of which the earlier opens four Timers and the later leads to `Wrong`. */
export const gateway = () => model(splits("Split"), `<bpmn:eventBasedGateway id="Gate"/>`, pauses("Early", 5), pauses("TooLate", 8), splits("Fan"), user("Wrong"), ...range(4).map((n) => pauses(`Four${n}`, 3_600)), longWaits.elements,
  along(["Start", "Split", "Gate", "Early", "Fan"], ["Gate", "TooLate", "Wrong", "End"], ...range(4).map((n) => ["Fan", `Four${n}`, "End2"]), ...longWaits.lines));
/** A reminder 5 s after the start, which leads to `Told` and three Timers, and the deadline of its task at 8 s, which leads to `Late`. */
export const remindedFirst = () => model(splits("Split"), user("U"), `<bpmn:boundaryEvent id="Remind" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition id="RemindD"><bpmn:timeDuration>PT5S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:boundaryEvent>`, deadline(8),
  splits("Fan"), user("Told"), user("Late"), ...range(3).map((n) => pauses(`Three${n}`, 3_600)), longWaits.elements,
  along(["Start", "Split", "U", "End"], ["Remind", "Fan", "Told", "End2"], ["Deadline", "Late", "End"], ...range(3).map((n) => ["Fan", `Three${n}`, "End2"]), ...longWaits.lines));
