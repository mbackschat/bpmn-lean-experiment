package org.bpmnlean.cibseven;

import static org.cibseven.bpm.engine.impl.history.event.HistoryEventTypes.JOB_CREATE;
import static org.cibseven.bpm.engine.impl.history.event.HistoryEventTypes.JOB_DELETE;
import static org.cibseven.bpm.engine.impl.history.event.HistoryEventTypes.JOB_FAIL;
import static org.cibseven.bpm.engine.impl.history.event.HistoryEventTypes.JOB_SUCCESS;

import java.util.List;
import org.cibseven.bpm.engine.impl.cfg.ProcessEngineConfigurationImpl;
import org.cibseven.bpm.engine.impl.history.HistoryLevelAudit;
import org.cibseven.bpm.engine.impl.history.event.HistoryEventType;

/**
 * The oracle's history level (CIB-CFG-0001): audit plus the job log, so the runner sees every job CIB created, one a
 * command created and removed again included, and numbers a job as the kernel does (`CibSevenOccurrences`). CIB writes
 * the job log only where the level produces its events (`HistoricJobLogManager.java:183-185,235-239`), which among the
 * built-in levels only full does (`HistoryLevelFull.java:36-38`), producing every detail event besides. Execution never
 * branches on the level, which gates only the history events CIB produces (owner approval 2026-12-09).
 */
final class CibSevenHistoryLevel extends HistoryLevelAudit {

  /** The name `profiles/cibseven-2.2.0/profile.json` declares as `environment.historyLevel`. */
  static final String NAME = "audit+jobLog";

  /** Outside the built-in levels' ids, 0 to 3 (`HistoryLevelNone` to `HistoryLevelFull`). */
  static final int ID = 21;

  static final CibSevenHistoryLevel INSTANCE = new CibSevenHistoryLevel();

  private CibSevenHistoryLevel() {}

  /** Registers the level (`setCustomHistoryLevels`, read by `initHistoryLevel`) and selects it. */
  static void install(ProcessEngineConfigurationImpl configuration) {
    configuration.setCustomHistoryLevels(List.of(INSTANCE));
    configuration.setHistory(NAME);
  }

  @Override
  public int getId() {
    return ID;
  }

  @Override
  public String getName() {
    return NAME;
  }

  @Override
  public boolean isHistoryEventProduced(HistoryEventType eventType, Object entity) {
    return super.isHistoryEventProduced(eventType, entity)
        || JOB_CREATE == eventType
        || JOB_FAIL == eventType
        || JOB_SUCCESS == eventType
        || JOB_DELETE == eventType;
  }
}
