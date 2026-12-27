package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import org.junit.Test;

/**
 * The runner is an external task's worker: the task is an open effect wait under its topic's descriptor, and an
 * `effectResult` locks that one task and reports it. The questions the `call-raised-outputs` schedules ask about the
 * Call's outputs are answered by their retained evidence, not here.
 */
public class CibSevenExternalTaskTest {

  private static final Path PROJECT_ROOT = Path.of("../..").toAbsolutePath().normalize();
  private static final String WITNESSES = "scenarios/open-rows/call-raised-outputs/";
  private static final String RESOURCES = "runners/cibseven/src/test/resources/org/bpmnlean/cibseven/";

  @Test
  public void publishesAnExternalTaskAsAnEffectWaitAndReportsItsBpmnError() throws Exception {
    var result = run(WITNESSES + "external-thrower-at-busy-root.scenario.json");
    assertEquals("committed", result.get("outcome").get("outcome").asText());
    var states = states(result);
    assertEquals(List.of("ServiceTask_Wire:1", "UserTask_Frame:1"), names(states.getFirst()));
    var detail = states.getFirst().get("openWaits").get(0).get("detail");
    assertEquals("effect", detail.get("kind").asText());
    assertEquals("urn:bpmn-lean:effect-protocol:camunda-external-task-v1", detail.get("protocol").asText());
    assertEquals("wire", detail.get("operation").asText());
    assertEquals(List.of("UserTask_Recover:1"), names(states.get(1)));
  }

  @Test
  public void completesAnExternalTaskWithItsOutputs() throws Exception {
    var states = states(run(RESOURCES + "CibSevenExternalTaskTest.success.json"));
    assertEquals(List.of("UserTask_Frame:1"), names(states.get(1)));
    assertEquals(List.of("UserTask_AfterBuild:1"), names(states.get(2)));
    var passed = new ArrayList<String>();
    for (var variable : states.get(2).get("variables")) {
      passed.add(variable.get("name").asText() + "=" + variable.get("value").get("value").asText());
    }
    assertEquals(List.of("progress=wired", "seed=a"), passed);
  }

  /** CIB's `handleFailure` takes the worker's absolute retry count, so a count the runner chose would answer for it. */
  @Test
  public void refusesATechnicalFailureBecauseTheScenarioStatesNoRetryCount() {
    var refused = assertThrows(
        IllegalStateException.class, () -> run(RESOURCES + "CibSevenExternalTaskTest.technical-failure.json"));
    assertEquals(
        "An external task's technical failure needs the worker's retry count, which the scenario does not state",
        refused.getMessage());
  }

  private static JsonNode run(String scenario) throws Exception {
    try (var runner = CibSevenScenarioRunner.create()) {
      var result = runner.run(ScenarioJson.read(PROJECT_ROOT.resolve(scenario)), PROJECT_ROOT);
      return new ObjectMapper().readTree(ScenarioJson.write(result));
    }
  }

  private static List<JsonNode> states(JsonNode result) {
    var states = new ArrayList<JsonNode>();
    for (var observation : result.get("trace")) {
      if ("state".equals(observation.get("kind").asText())) {
        states.add(observation);
      }
    }
    return states;
  }

  private static List<String> names(JsonNode state) {
    var names = new ArrayList<String>();
    for (var wait : state.get("openWaits")) {
      names.add(wait.get("id").get("elementId").asText() + ":" + wait.get("id").get("activation").asLong());
    }
    return names;
  }
}
