package org.bpmnlean.cibseven;

import java.util.HashSet;
import java.util.Set;
import org.cibseven.bpm.engine.ProcessEngine;

/**
 * The runner's one way to run a CIB job, which runs each job at most once per input: the kernel reads every execution
 * of a job as an input of its own (AD8; a failed run lowers the job's retries and commits, CIB-EXT-0013), so a second
 * execution of one job inside one input is a harness defect, refused before CIB runs it. Every job runs
 * unauthenticated, as CIB's job executor runs it: a job run through `ManagementService#executeJob` keeps the caller's
 * authentication (`ExecuteJobsCmd.java:92-123`), which no CIB deployment does.
 */
final class CibSevenJobRuns {
  private final ProcessEngine engine;
  private final Set<String> ran = new HashSet<>();

  CibSevenJobRuns(ProcessEngine engine) {
    this.engine = engine;
  }

  /** Begins an input: every job may run once more. */
  void beginInput() {
    ran.clear();
  }

  /** Runs `jobId` as CIB's job executor would, refusing a job this input already ran. */
  void execute(String jobId) {
    admit(jobId);
    engine.getIdentityService().clearAuthentication();
    engine.getManagementService().executeJob(jobId);
  }

  /** Records `jobId`'s run in the current input; a second run of it there is refused. */
  void admit(String jobId) {
    if (!ran.add(jobId)) {
      throw new IllegalStateException(
          "Job " + jobId + " would run twice in one input; each run of a job is an input of its own (AD8)");
    }
  }
}
