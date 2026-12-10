package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import com.fasterxml.jackson.databind.ObjectMapper;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.TimeZone;
import org.junit.Test;

/**
 * The oracle's JVM zone is the time zone every profile with a CIB oracle declares (CIB-CFG-0013): CIB's Timer calendars
 * and Cron read the JVM default zone, and the kernel's calendar is UTC.
 */
public class CibSevenTimeZoneTest {

  private static final Path PROFILES = Path.of("../../profiles").toAbsolutePath().normalize();

  @Test
  public void runsInTheZoneEveryOracleProfileDeclares() throws Exception {
    assertEquals(CibSevenScenarioRunner.TIME_ZONE, TimeZone.getDefault().getID());
    var oracles = 0;
    try (var directories = Files.list(PROFILES)) {
      for (var profile : directories.map(directory -> directory.resolve("profile.json")).filter(Files::isRegularFile).sorted().toList()) {
        var document = new ObjectMapper().readTree(profile.toFile());
        if (!document.has("oracle")) continue;
        oracles += 1;
        assertEquals(profile.toString(), CibSevenScenarioRunner.TIME_ZONE,
            document.get("environment").get("timeZone").asText());
      }
    }
    assertTrue("no profile names a CIB oracle", oracles > 0);
  }
}
