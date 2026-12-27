package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;

import java.nio.file.Path;
import java.util.List;
import java.util.stream.Collectors;
import org.bpmnlean.cibseven.CibSevenScriptedEffect.ArmedRead;
import org.bpmnlean.cibseven.CibSevenScriptedEffect.ReadNames;
import org.bpmnlean.cibseven.ScenarioProtocol.CommandObservation;
import org.bpmnlean.cibseven.ScenarioProtocol.CommandOutcome;
import org.bpmnlean.cibseven.ScenarioProtocol.ProcessStatus;
import org.bpmnlean.cibseven.ScenarioProtocol.ScenarioResult;
import org.bpmnlean.cibseven.ScenarioProtocol.StateObservation;
import org.junit.Test;

/**
 * Which value of a process variable each run of an asynchronous Service Task's job reads when a User Task beside it
 * overwrites the variable, once through an input parameter (`arg` = `${x}`) and once directly (`x`). Each case prints the
 * pairs its calls read as one `READ-TIME` line and asserts only the course of the process; the control, in which nothing
 * writes, asserts its pairs too.
 */
public class CibSevenRetryReadTimeTest {

  private static final Path PROJECT_ROOT = Path.of("../..").toAbsolutePath().normalize();
  private static final String RESOURCES =
      "runners/cibseven/src/test/resources/org/bpmnlean/cibseven/CibSevenRetryReadTimeTest.";

  @Test
  public void readsTheUnchangedValueOnARetry() throws Exception {
    var reads = run("J0", List.of("start", "b-fails", "b-succeeds", "u-completes"), List.of("b-fails", "b-succeeds"));
    assertEquals(
        List.of(new ArmedRead("b-fails", "old", "old"), new ArmedRead("b-succeeds", "old", "old")), reads);
  }

  @Test
  public void readsAfterAWriteBeforeTheFirstRun() throws Exception {
    run("J1", List.of("start", "u-writes-new", "b-succeeds"), List.of("b-succeeds"));
  }

  @Test
  public void readsAfterAWriteBetweenAFailedRunAndItsDueRetry() throws Exception {
    run("J2", List.of("start", "b-fails", "u-writes-new", "b-succeeds"), List.of("b-fails", "b-succeeds"));
  }

  @Test
  public void readsAfterAWriteBetweenAnIncidentAndItsRepair() throws Exception {
    run(
        "J3",
        List.of("start", "b-fails-1", "b-fails-2", "b-fails-3", "u-writes-new", "repair", "b-succeeds"),
        List.of("b-fails-1", "b-fails-2", "b-fails-3", "b-succeeds"));
  }

  /** Runs the case, prints its reads, and requires every command committed, B called by exactly `calls`, and the end. */
  private static List<ArmedRead> run(String name, List<String> commands, List<String> calls) throws Exception {
    try (var runner = CibSevenEngineScenarioRunner.create(true)) {
      runner.effects().recordArmedReads(new ReadNames("arg", "x"));
      ScenarioResult result;
      try {
        result = runner.run(
            ScenarioJson.read(PROJECT_ROOT.resolve(RESOURCES + name + ".json")),
            PROJECT_ROOT,
            CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
      } finally {
        System.out.println("READ-TIME " + name + " " + runner.effects().armedReads().stream()
            .map(read -> read.commandId() + ": arg=" + read.mapped() + " x=" + read.direct())
            .collect(Collectors.joining("; ")));
      }
      var reads = runner.effects().armedReads();
      assertEquals(
          commands.stream().map(command -> new CommandObservation(command, CommandOutcome.COMMITTED)).toList(),
          result.trace().stream().filter(CommandObservation.class::isInstance).toList());
      assertEquals(calls, reads.stream().map(ArmedRead::commandId).toList());
      assertEquals(ProcessStatus.COMPLETED, ((StateObservation) result.trace().getLast()).status());
      return reads;
    }
  }
}
