/**
 * The messages of ours that the operator log shows, each for a fact that neither an error's class nor its throw site
 * names well enough.
 *
 * Every other message stays out of the log, because it can quote the stored value that could not be read. So a text here
 * takes no value in.
 */
export const FailureDiagnosis = {
  ActionHistoryUndelivered: "A look at the action history was refused, because the recovery Worker had not delivered an action two seconds after the look began; nothing is lost; check that the recovery Worker runs and what it reports",
  AuditEventDamaged: "The platform cannot read an event that it has stored for the action history and not delivered yet, which entry names by its number, so it delivers none after it either; nothing of it is lost, and until the event can be read, the action history cannot be shown; everything else goes on, except that local mode refuses every action on a task where entry names a workAuditEvent; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  BusinessKeysUnreadable: "Business keys of instances could not be read, so a list of tasks, of process instances or, in a search, of incidents shows some entries or all of them without their keys; nothing else is missing from the list, and nothing keeps a task from being worked on; the lists of tasks and of incidents say so once while that lasts, the one of process instances each time; the keys are in the table bpmn_platform.operate_business_keys, in local mode in business_keys",
  DirectStartUndecided: "A start was answered with startUndecided, because its outcome was neither stored nor told by the engine in time; its instance may exist, and nothing was sent again; the same request, or the recovery Worker of the shared platform, asks the engine again; check that the engine runs with a Worker; if it stays so, the README of the platform server says how to look this instance up in Temporal and when a new start is safe",
  DefinitionEntryDamaged: "This release cannot read what the platform stored of the definition version, timer, planned start or calls that entry names, so lists only count it and what needs it waits; what the engine has of it, as its timer or the planned start, can go on starting instances; everything else goes on; this line comes once for each entry since the start; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  EngineCallsUnfit: "The engine cannot take a saved definition version with the processes it calls as they are now, so the version is not in use; the page Definitions marks it, and its page there says why and what to deploy, after which the version is taken by itself; a later version of the same process takes its place; this line comes once for each reason",
  EngineConnection: "The connection to the engine failed; check PLATFORM_TEMPORAL_ADDRESS and that Temporal is running, then PLATFORM_TEMPORAL_TLS and what belongs to it: the CA and the name of the server's certificate, the client certificate and the API key; an engine Worker with the same settings says at its start what was refused",
  EngineDeploymentsFull: "The engine has taken all deployments that it can ever take, so it refuses every new definition version for good; running instances, starts and timers of the versions it has go on; new versions need an installation with an engine and storage of its own",
  EngineDeploymentsRunningOut: "The engine has taken at least four fifths of the deployments that it can ever take, and after the last it refuses every new definition version for good; the answer to each deployment says how many it has taken; every deployed file counts, also an unchanged one, so deploy only what changed, and plan an installation with an engine and storage of its own",
  EnginePopulationGone: "The engine has no population for PLATFORM_TEMPORAL_TASK_QUEUE, or its ingress has ended, so no definition version registers and no Message, Signal or Condition reaches an instance; create one that never was with the engine Worker's command create-population; one that ended does not begin again, so a new one needs another Task Queue or Namespace",
  EnginePopulationOtherVersion: "The engine's population was made by another version of this software, so it registers no definition version of this one and takes no command, however often it is asked; begin with a fresh population and with empty storage of the platform, since no version reads another's stored state",
  EnginePopulationStands: "The engine's population stands because one of its Activities failed for good, a Workflow that holds part of its registry is gone, or an instance or a deployment it needs does not answer; it tries again each minute, and what waits is done once that succeeds; see the reason in Temporal, at the pending Activity of the population's Workflow, which must not be completed by hand",
  EngineProfileUnknown: "PLATFORM_ENGINE_DEPLOYMENT_JSON does not hold the profile a pending definition version was deployed under, so the version and the later ones of its Process stay pending; name the profile there again",
  EngineRegistrationUndecided: "The engine could not decide a definition version's registration, because of what other Processes registered, of its own reading limits or because it did not finish checking the version's model within its limits, which can happen again to a model that takes long to check; the version and the later ones of its Process stay pending, and the next deployment of the Process or recovery asks again",
  EngineRegistrationUnanswered: "A definition version's registration got no answer from the engine, or the answer could not be stored; the version and the later ones of its Process stay pending, and the next deployment of the Process or recovery asks again; check that the engine runs with a Worker",
  EngineStartUndecided: "A stored start could not be sent, because of what the engine deployment serves, of what waits for engine support (host.requestLoop, which no setting serves), of its reading limits or of a registration the engine does not hold; nothing was sent, the start stays stored and the next recovery asks again",
  EngineVersionsUntold: "The engine did not tell in time which definition versions it has, so a deployment was refused and nothing of it was stored; check that the engine runs with a Worker, then deploy again",
  ExecutionHistoryRefused: "The engine cannot continue the retained execution history",
  ExecutionHistoryUnknown: "The engine does not know a Process instance whose history the platform has not read whole, so it is not read further; check first that PLATFORM_TEMPORAL_ADDRESS and PLATFORM_TEMPORAL_NAMESPACE name the same server and Namespace as before; otherwise the server deleted the instance some time after its end, or somebody did, or the server lost its data; the platform asks again, at the latest every five minutes, and goes on once the engine knows the instance again",
  IncidentsUnreadable: "The incidents of a Process instance cannot be read, because the platform could not work up what the engine told of them, or because what the platform stored of them or of the instance is damaged; nothing changes for the instance in the engine and everything else goes on, but the list of incidents counts the instance as one that could not be read, and none of its incidents can be retried or cancelled here; right after an update this ends by itself; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  InstanceEndsAttempts: "Two attempts in a row to read a Process instance ended without a word, as they do when the recovery Worker ends in them, so the lists of tasks and incidents tell the instance as one that could not be read; it is read again all the same; see why the recovery Worker ended, as for want of memory, and look the instance up in Temporal",
  InstanceIdentityUnreadable: "The stored record of the Process instance cannot be read or contradicts itself, so it is counted among the unknown instances and not named there, and cannot be released on the page",
  InstanceListRefused: "Temporal has no room for another question to its list of running instances at the moment, mostly as its Namespace is at its limit of such questions a second, so the lists of tasks and incidents grow older until it answers again; the platform waits and asks again; if this line comes often, see who else asks that list, and give the frontends of Temporal a higher frontend.namespaceRPS.visibility, which is 10 unless it is set",
  InstanceListSlow: "Temporal gives its list of running instances so slowly that the platform sees each of them again only after more than 30 seconds, so the lists of tasks and incidents say that they are old, and pages of instances and step metrics are unavailable now and then; see what keeps Temporal's store busy, as many steps at once on the SQLite store of the evaluation distribution do; with very many running instances set PLATFORM_PROJECTION_MAX_AGE_MS of the servers higher",
  InstanceReadingFails: "What the engine told of a Process instance could not be worked up, twice in a row or because the shared database refuses it, so the lists of tasks and incidents tell the instance as one that could not be read; it is read again all the same; the line before this one of the same instance or family says what failed; report it to the maintainers with the file of the model",
  InstanceRecordDamaged: "The record for the operations or the one for the tasks of a Process instance cannot be read or contradicts its confirmed start, or the two contradict each other and that start cannot be read; everything else goes on, and nothing changes for the instance in the engine, whether it runs or has ended, but the lists that need the record only count the instance, without its name; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  InstanceReleaseDamaged: "The platform cannot read what it stored of a release of Process instances that Temporal did not know, which entry names, so the page Incidents only counts it among the last releases; the release took place all the same and its instances stay released; this line comes once for each such release since the start; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  InstanceSearchDamaged: "This release cannot read what the search for instances without a record stored of a Process instance, so that instance is not taken up and the lists go on saying that instances are missing; the search goes on with all others; this line comes once for each instance since the start; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  InstanceStartDamaged: "The confirmed start of a Process instance cannot be read, or contradicts its records for the operations and for the tasks, which agree with each other; the instance is shown and used by these records as before, unless another line names it too; check the disk; with the local databases, stop the server and copy the whole data directory",
  LocalDefinitionsSchema: "The local definitions database does not have the schema of this release; keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory, because the local databases belong together",
  LocalFileDamaged: "A file of the local data directory is damaged or is no database, so whatever needs the damaged part of it fails, or the server does not start; stop the server, the Worker and Temporal, replace or delete no single file, check the disk, and do what the backup and restore guide says under \"If a file of the local mode is damaged or missing\"",
  LocalFileMissing: "A file of the local data directory is missing or empty while others hold data, so the server does not start: they belong together, and beside a new one the others would refuse what people do; put back a copy of the whole directory, or without one keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory; the backup and restore guide says under \"If a file of the local mode is damaged or missing\" what is lost then",
  LocalIncidentAuditSchema: "The local incident audit database does not have the schema of this release; keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory, because the local databases belong together",
  LocalOperateSchema: "The local Operate database does not have the schema of this release; keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory, because the local databases belong together",
  LocalWorkAuditSchema: "The local Work audit database does not have the schema of this release; keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory, because the local databases belong together",
  LocalWorkSchema: "The local Work database does not have the schema of this release; keep the old PLATFORM_DATA_DIRECTORY and set it to a new, empty directory, because the local databases belong together",
  NothingReadYet: "No recovery Worker has read anything from the engine yet, so the lists of tasks and incidents are answered with 503; right after the first start of an installation or an upgrade this ends by itself within seconds; if it stays so, check that the recovery Worker runs, with the shared database of this server, and what it reports; each of the two lists says so once",
  OpenTasksUnreadable: "The open tasks of a Process instance cannot be read, because the platform could not work up what the engine told of them, or because what the platform stored of them or of the instance is damaged; nothing changes for the instance in the engine and everything else goes on, but the list of tasks counts the instance as one that could not be read, and none of its tasks can be worked on here; right after an update this ends by itself; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  PlannedStartFailed: "The Workflow that was to fire a planned start failed or was ended before the engine answered it, and Temporal has no instance of it; see the reason in Temporal, at the closed Workflow of the type runTimerStartFiring from the time of the start; once that time has passed the start can be removed from the list of its version, and another one planned if it is still wanted",
  PlannedStartForgotten: "Temporal holds nothing that tells whether a planned start fired, neither its Schedule with the firing nor an instance of it; it deletes both some time after their end, but look whether somebody deleted them or the server lost its data; once its time has passed the start can be removed from the list of its version",
  PlannedStartIdTaken: "Another installation of this software in the same Temporal Namespace, or an earlier one of your own from before an update or a new Task Queue name, holds the ID of the Temporal Schedule for a planned start, because a Schedule ID names only the process, its version number and the ID of the planned start, so this one is not in Temporal and starts nothing; the Schedule of the other one starts Workflows on another Task Queue than PLATFORM_TEMPORAL_TASK_QUEUE; that Schedule goes only once its own installation has cleaned up after its date or a cancellation, or seven days after its last event in Temporal, which keeps a paused one for good; if its installation runs no more, delete it in Temporal, otherwise never by hand; a recovery Worker asks for this start again within five minutes, a server in local mode only at its next start or when somebody reads it; for later, give each installation a Namespace of its own, or let the programs that plan starts use different IDs",
  PlannedStartUnconfirmed: "What the platform has stored of a planned start does not fit what Temporal holds of it, or its definition version can no longer be read, so nobody can say whether it starts its instance; its Schedule in Temporal, which carries the ID of the process and starts Workflows of the type runTimerStartFiring, was changed, paused or deleted by hand, or the engine or the database was put back to an older state than the other; undo a change or a pause there and refresh the start on the page of its version, which then tells it as planned or cancelled again; one whose Schedule is gone starts nothing any more and can be removed from the list of its version once its date has passed; a recovery Worker does not ask for it again, a reading does",
  PlannedStartUnserved: "A planned start is stored and does not stand in Temporal, because the engine as it is set up does not serve what the definition version needs; compare PLATFORM_ENGINE_DEPLOYMENT_JSON with what the version's steps use; once it is served a recovery Worker plans the start within five minutes, a server in local mode only at its next start or when somebody reads it; if its date passes before, it starts nothing",
  RecordsLost: "Records of Process instances are gone from the table bpmn_platform.work_processes or bpmn_platform.operate_process_instances, so the lists of tasks and incidents lack what these instances have; the backup and restore guide says under \"If records of instances are lost\" how to have them recorded again",
  RequestUnanswered: "A request got no answer in time and was told so, as when the engine runs without a Worker; its work goes on and may still take effect; check that the engine runs with a Worker",
  SharedDatabaseSchema: "The shared database does not have the schema epoch of this release; run the migrations of this release, or start the release that the database belongs to",
  SharedDatabaseUnanswered: "The shared database did not answer the readiness check; check PLATFORM_POSTGRESQL_RUNTIME_URL and that the migrations have run",
  SharedDatabaseVersion: "The shared database is not PostgreSQL 18",
  StepHistoryUnknown: "The engine does not know an ended Process instance whose steps the platform has not read whole; once it has found its engine for an hour, and Temporal shows no older state than before, the platform gives these steps up for good and marks them as missing; until then it asks again",
  StepHistoryRefused: "The retained step history of the Process instance cannot be continued from the engine",
  RecordNotUnderstood: "The program could not read a stored record that may be sound, which looks like a mistake in the program and not like damage; everything else goes on, but a list that needs the record only counts it, without what it holds, and where entry names an audit event, actions are refused; repair nothing in the database, and report this line, which names the class of the error under cause; it comes once for each record since the start; the backup and restore guide says under \"If a single record cannot be read\" what to do",
  StepCountsDamaged: "The step counts that the platform stored of a Process instance could not be read when an operator released it; the release took place, the step metrics are right and nobody needs these counts any more; but something damaged the shared database, so check its disk and copy the database as it is now, as the backup and restore guide says under \"If a single record cannot be read\"",
  StepNamesUnreadable: "Names of steps could not be read from the stored files of definition versions, so the list of incidents shows entries without them and a search there may miss an entry by its name; nothing else is missing from the list; it says so once while the shared database or the file store does not answer, and once for each file that is damaged or gone",
  TimerStartMissed: "The timer of a definition version has a date for which no instance is known, or it stopped and starts nothing more; the page Operations, Timers, names the process and says why; this line comes once for each reason and again after somebody marked it as done",
  WaitingVersionNameless: "The platform cannot read to which process a stored definition version belongs that the engine has not taken yet, so no waiting version of any process comes into use, and every version deployed from now on is stored and waits too, for as long as that stays so; it does not end by itself; running instances and the versions in use go on; the backup and restore guide says under \"If a single record cannot be read\" how to end it",
} as const;

export type FailureDiagnosis = typeof FailureDiagnosis[keyof typeof FailureDiagnosis];

/** The files of a local data directory. The log may name one, since its name is fixed and quotes nothing. */
export const LocalStoreFile = {
  Definitions: "definitions.sqlite",
  ProcessInstances: "process-instances.sqlite",
  Work: "work.sqlite",
  Audit: "audit.sqlite",
  IncidentAudit: "incident-audit.sqlite",
} as const;
export type LocalStoreFile = typeof LocalStoreFile[keyof typeof LocalStoreFile];

export const DamagedEntryKind = {
  DefinitionVersion: "definitionVersion",
  /** What the platform keeps of a version's calls into other files. */
  CallsOfVersion: "callsOfVersion",
  PlannedStart: "plannedStart",
  TimerStart: "timerStart",
  /** An operator's release of instances that the engine did not know. */
  InstanceRelease: "instanceRelease",
  /** An event of the action history that is not delivered yet: of an action on a task, or on an incident. */
  WorkAuditEvent: "workAuditEvent",
  IncidentAuditEvent: "incidentAuditEvent",
} as const;
export type DamagedEntryKind = typeof DamagedEntryKind[keyof typeof DamagedEntryKind];

/** Which stored entry cannot be read, by its identity alone; a part of it that cannot be read itself is absent. */
export type DamagedEntry = Readonly<{ kind: DamagedEntryKind; processId?: string; version?: number; scheduleId?: string; releaseId?: string; ordinal?: number }>;

/** A failure whose message the operator log shows, with the Process instance, the stored entry or the local file it concerns. */
export class DiagnosedFailure extends Error {
  readonly diagnosis: FailureDiagnosis;
  readonly processInstanceId: string | undefined;
  readonly entry: DamagedEntry | undefined;
  readonly file: LocalStoreFile | undefined;

  constructor(
    diagnosis: FailureDiagnosis,
    options: Readonly<{ processInstanceId?: string; entry?: DamagedEntry; file?: LocalStoreFile; cause?: unknown }> = {},
  ) {
    super(diagnosis, Object.hasOwn(options, "cause") ? { cause: options.cause } : undefined);
    this.name = "DiagnosedFailure";
    this.diagnosis = diagnosis;
    this.processInstanceId = options.processInstanceId;
    this.entry = options.entry;
    this.file = options.file;
  }
}
