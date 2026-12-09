package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.fasterxml.jackson.databind.ObjectMapper;
import java.nio.file.Files;
import java.nio.file.Path;
import org.cibseven.bpm.engine.impl.history.HistoryLevel;
import org.cibseven.bpm.engine.impl.history.event.HistoryEventTypes;
import org.junit.Test;

/**
 * The oracle runs under the history level every profile with a CIB oracle declares (CIB-CFG-0001), which adds only the
 * job log to audit.
 */
public class CibSevenHistoryLevelTest {

  private static final Path PROFILES = Path.of("../../profiles").toAbsolutePath().normalize();

  @Test
  public void runsTheEngineUnderEveryOracleProfilesHistoryLevel() throws Exception {
    var bundle = CibSevenEngineBundleFactory.create(true);
    try {
      var running = bundle.configuration().getHistoryLevel().getName();
      assertEquals(CibSevenHistoryLevel.NAME, running);
      var oracles = 0;
      try (var directories = Files.list(PROFILES)) {
        for (var profile : directories.map(directory -> directory.resolve("profile.json")).filter(Files::isRegularFile).sorted().toList()) {
          var document = new ObjectMapper().readTree(profile.toFile());
          if (!document.has("oracle")) continue;
          oracles += 1;
          assertEquals(profile.toString(), running, document.get("environment").get("historyLevel").asText());
        }
      }
      assertTrue("no profile names a CIB oracle", oracles > 0);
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
