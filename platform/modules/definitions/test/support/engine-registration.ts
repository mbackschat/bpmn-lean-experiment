/** A stand-in for the engine's registration of deployed definition versions in the definitions module's tests. */
import {
  DefinitionRegistrationStatus,
  type DefinitionCompiler,
  type DefinitionVersionRegistrar,
  type DefinitionVersionRegistrationRequest,
} from "@bpmn-lean/platform-engine-gateway";

/** A registrar that registers every version, recording each request in `registered`, and tells of none that the platform lost, nor of any notice. */
export function registeringEngine(): DefinitionVersionRegistrar & Pick<DefinitionCompiler, "readDefinitionNotices"> & Readonly<{ registered: DefinitionVersionRegistrationRequest[] }> {
  const registered: DefinitionVersionRegistrationRequest[] = [];
  return {
    registered,
    registerDefinitionVersion: async (request) => {
      registered.push(request);
      return { status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } };
    },
    registeredVersions: async () => ({ versions: [], unreadable: [] }),
    recordedVersion: async () => null,
    readDefinitionNotices: async () => ({ notices: [], historyDays: { kind: "none" }, userTasks: [], declared: [], messageNames: [] }),
  };
}
