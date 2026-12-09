package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.fasterxml.jackson.databind.ObjectMapper;
import java.nio.file.Path;
import org.cibseven.bpm.engine.impl.history.HistoryLevel;
import org.cibseven.bpm.engine.impl.history.event.HistoryEventTypes;
import org.junit.Test;

/** The oracle runs under the history level its profile declares (CIB-CFG-0001), which adds only the job log to audit. */
public class CibSevenHistoryLevelTest {

  private static final Path PROFILE =
      Path.of("../../profiles/cibseven-2.2.0/profile.json").toAbsolutePath().normalize();

  @Test
  public void runsTheEngineUnderTheProfilesHistoryLevel() throws Exception {
    var declared = new ObjectMapper().readTree(PROFILE.toFile()).get("environment").get("historyLevel").asText();
    var bundle = CibSevenEngineBundleFactory.create(true);
    try {
      assertEquals(declared, bundle.configuration().getHistoryLevel().getName());
      assertEquals(CibSevenHistoryLevel.NAME, declared);
    } finally {
      bundle.engine().close();
    }
  }

  @Test
  public void producesTheAuditEventsAndTheJobLogOnly() {
    for (var type : HistoryEventTypes.values()) {
      var expected = HistoryLevel.HISTORY_LEVEL_AUDIT.isHistoryEventProduced(type, null)
          || "job".equals(type.getEntityType());
      assertEquals(type.name(), expected, CibSevenHistoryLevel.INSTANCE.isHistoryEventProduced(type, null));
    }
    assertTrue(CibSevenHistoryLevel.INSTANCE.isHistoryEventProduced(HistoryEventTypes.JOB_CREATE, null));
    assertFalse(CibSevenHistoryLevel.INSTANCE.isHistoryEventProduced(HistoryEventTypes.INCIDENT_CREATE, null));
  }
}
