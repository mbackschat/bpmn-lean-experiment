/** What in a file without a drawing keeps the platform from drawing it. */
export enum LayoutLimit {
  SeveralProcesses = "severalProcesses",
  Collaboration = "collaboration",
  CallActivity = "callActivity",
  DataStore = "dataStore",
  Group = "group",
  TextAnnotation = "textAnnotation",
  Association = "association",
  SeveralDataSources = "severalDataSources",
}

/** The generated layout does not cover this file, which no repeat changes. It is a property of the source and no failure. */
export class LayoutUnsupportedError extends Error {
  constructor(readonly limit: LayoutLimit) {
    super(`the generated layout does not support this source: ${limit}`);
    this.name = "LayoutUnsupportedError";
  }
}
