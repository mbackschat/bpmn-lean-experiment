package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Date;
import java.util.List;
import java.util.Map;
import org.bpmnlean.cibseven.CibSevenScriptedEffect.ArmedRead;
import org.bpmnlean.cibseven.CibSevenScriptedEffect.ReadNames;
import org.bpmnlean.cibseven.ScenarioProtocol.CommandObservation;
import org.bpmnlean.cibseven.ScenarioProtocol.CommandOutcome;
import org.bpmnlean.cibseven.ScenarioProtocol.ProcessStatus;
import org.bpmnlean.cibseven.ScenarioProtocol.ScenarioResult;
import org.bpmnlean.cibseven.ScenarioProtocol.StateObservation;
import org.cibseven.bpm.engine.ProcessEngine;
import org.cibseven.bpm.engine.externaltask.LockedExternalTask;
import org.cibseven.bpm.engine.impl.util.ClockUtil;
import org.junit.Test;

/**
 * When a Service Task reads process data while a User Task beside it overwrites the variable it reads, once through an
 * input parameter (`arg` = `${x}`) and once directly (`x`). Every run of an asynchronous Service Task's job evaluates the
 * mapping and reads the scope anew, the first run included (CIB-OP-0013). An external task's mapping is evaluated once,
 * when CIB creates the task, while each fetch reads the visible variables anew (CIB-LIM-0090).
 */
public class CibSevenRetryReadTimeTest {

  private static final Path PROJECT_ROOT = Path.of("../..").toAbsolutePath().normalize();
  private static final String RESOURCES =
      "runners/cibseven/src/test/resources/org/bpmnlean/cibseven/CibSevenRetryReadTimeTest.";
  private static final String WORKER = "read-time-worker";

  @Test
  public void readsTheUnchangedValueOnARetry() throws Exception {
    assertReads(
        "J0",
        List.of("start", "b-fails", "b-succeeds", "u-completes"),
        List.of(read("b-fails", "old"), read("b-succeeds", "old")));
  }

  @Test
  public void readsAWriteMadeBeforeTheFirstRun() throws Exception {
    assertReads(
        "J1", List.of("start", "u-writes-new", "b-succeeds"), List.of(read("b-succeeds", "new")));
  }

  @Test
  public void readsAWriteMadeBetweenAFailedRunAndItsDueRetry() throws Exception {
    assertReads(
        "J2",
        List.of("start", "b-fails", "u-writes-new", "b-succeeds"),
        List.of(read("b-fails", "old"), read("b-succeeds", "new")));
  }

  @Test
  public void readsAWriteMadeBetweenAnIncidentAndItsRepair() throws Exception {
    assertReads(
        "J3",
        List.of("start", "b-fails-1", "b-fails-2", "b-fails-3", "u-writes-new", "repair", "b-succeeds"),
        List.of(
            read("b-fails-1", "old"),
            read("b-fails-2", "old"),
            read("b-fails-3", "old"),
            read("b-succeeds", "new")));
  }

  /**
   * An external task's worker reads at its fetch, so the case fetches, fails with retries left, and fetches again. It
   * drives CIB's own service: a scenario cannot state the retry count a worker's failure reports.
   */
  @Test
  public void keepsAnExternalTasksMappingAndFetchesTheVariableAnew() throws Exception {
    var engine = CibSevenTestEngine.create("retry-read-time");
    try (var bpmn = Files.newInputStream(PROJECT_ROOT.resolve(RESOURCES + "external.bpmn"))) {
      ClockUtil.setCurrentTime(new Date(0));
      engine.getRepositoryService().createDeployment().addInputStream("external.bpmn", bpmn).deploy();
      var instance = engine.getRuntimeService().startProcessInstanceByKey("Process_external", Map.of("x", "old"));
      var first = fetch(engine);
      engine.getExternalTaskService().handleFailure(first.getId(), WORKER, "scripted failure", 2, 60_000);
      var task = engine.getTaskService().createTaskQuery().processInstanceId(instance.getId()).singleResult();
      engine.getTaskService().complete(task.getId(), Map.of("x", "new"));
      ClockUtil.setCurrentTime(new Date(60_000));
      var second = fetch(engine);
      assertEquals(first.getId(), second.getId());
      assertEquals("arg=old x=old", pair(first));
      assertEquals("arg=old x=new", pair(second));
      assertEquals(Integer.valueOf(2), second.getRetries());
      engine.getExternalTaskService().complete(second.getId(), WORKER);
      assertEquals(0, engine.getRuntimeService().createProcessInstanceQuery().count());
    } finally {
      ClockUtil.reset();
      engine.close();
    }
  }

  private static LockedExternalTask fetch(ProcessEngine engine) {
    var tasks = engine.getExternalTaskService().fetchAndLock(1, WORKER).topic("read-time", 1_000).execute();
    assertEquals(1, tasks.size());
    return tasks.getFirst();
  }

  private static String pair(LockedExternalTask task) {
    return "arg=" + task.getVariables().get("arg") + " x=" + task.getVariables().get("x");
  }

  /** A run's two reads of one value: through the input parameter and directly. */
  private static ArmedRead read(String commandId, String value) {
    return new ArmedRead(commandId, value, value);
  }

  /** Runs the case and requires every command committed, B's calls to read exactly `expected`, and the process's end. */
  private static void assertReads(String name, List<String> commands, List<ArmedRead> expected)
      throws Exception {
    try (var runner = CibSevenEngineScenarioRunner.create(true)) {
      runner.effects().recordArmedReads(new ReadNames("arg", "x"));
      ScenarioResult result = runner.run(
          ScenarioJson.read(PROJECT_ROOT.resolve(RESOURCES + name + ".json")),
          PROJECT_ROOT,
          CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
      assertEquals(
          commands.stream().map(command -> new CommandObservation(command, CommandOutcome.COMMITTED)).toList(),
          result.trace().stream().filter(CommandObservation.class::isInstance).toList());
      assertEquals(expected, runner.effects().armedReads());
      assertEquals(ProcessStatus.COMPLETED, ((StateObservation) result.trace().getLast()).status());
    }
  }
}
