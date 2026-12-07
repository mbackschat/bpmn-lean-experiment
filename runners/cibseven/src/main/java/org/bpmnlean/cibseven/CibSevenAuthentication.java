package org.bpmnlean.cibseven;

import java.util.function.Supplier;
import org.bpmnlean.cibseven.ScenarioProtocol.Issuer;
import org.cibseven.bpm.engine.ProcessEngine;

/**
 * Authenticates an input's own calls as its issuer, and runs every job unauthenticated. CIB's job executor clears the
 * authentication after each job it runs, but a job run through `ManagementService#executeJob` keeps the caller's
 * (`ExecuteJobsCmd.java:92-123`), so a job the runner executes would otherwise run as the issuer, which no CIB
 * deployment does.
 */
final class CibSevenAuthentication {
  private CibSevenAuthentication() {}

  /** Runs `calls` authenticated as `issuer`, or unauthenticated when it is null, and clears it after them. */
  static <T> T as(ProcessEngine engine, Issuer issuer, Supplier<T> calls) {
    var identity = engine.getIdentityService();
    try {
      if (issuer != null) {
        identity.setAuthentication(issuer.userId(), issuer.groupIds());
      }
      return calls.get();
    } finally {
      identity.clearAuthentication();
    }
  }

  /** Executes a job as CIB's job executor would: with no authenticated user. */
  static void executeJob(ProcessEngine engine, String jobId) {
    engine.getIdentityService().clearAuthentication();
    engine.getManagementService().executeJob(jobId);
  }
}
