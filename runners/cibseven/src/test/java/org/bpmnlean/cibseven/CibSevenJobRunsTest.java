package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.stream.Stream;
import org.junit.Test;

/** Each run of a job is an input of its own (AD8), so no path of the runner runs one job twice in one input. */
public class CibSevenJobRunsTest {

  private static final Path MAIN = Path.of("src/main/java/org/bpmnlean/cibseven");

  @Test
  public void refusesASecondRunOfAJobInOneInputAndAdmitsItInTheNext() {
    var runs = new CibSevenJobRuns(null);
    runs.admit("7");
    runs.admit("8");
    assertThrows(IllegalStateException.class, () -> runs.admit("7"));
    runs.beginInput();
    runs.admit("7");
  }

  /** The ledger guards every path only while every job the runner runs goes through it. */
  @Test
  public void runsEveryJobThroughTheLedger() throws Exception {
    List<String> callers;
    try (Stream<Path> sources = Files.list(MAIN)) {
      callers = sources
          .filter(source -> read(source).contains(".executeJob("))
          .map(source -> source.getFileName().toString())
          .toList();
    }
    assertEquals(List.of("CibSevenJobRuns.java"), callers);
  }

  private static String read(Path source) {
    try {
      return Files.readString(source);
    } catch (IOException failed) {
      throw new IllegalStateException(failed);
    }
  }
}
