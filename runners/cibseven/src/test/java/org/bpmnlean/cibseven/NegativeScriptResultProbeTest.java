package org.bpmnlean.cibseven;

import java.util.LinkedHashMap;
import java.util.Map;
import org.cibseven.bpm.engine.ProcessEngine;
import org.cibseven.bpm.engine.variable.value.TypedValue;
import org.junit.Test;

/**
 * Prints what CIB Seven stores for a JavaScript Script Task's negative number. Each case is a Process of its own: the
 * script writes `result`, a second Script Task reads that variable back into `again`, and a User Task holds the
 * instance while both are read. A printed line is the finding; nothing is asserted.
 */
public final class NegativeScriptResultProbeTest {
  @Test
  public void printsTheStoredTypeOfEachResult() {
    var engine = CibSevenTestEngine.create("negative-script-result");
    try {
      for (var script : new String[] {
          "5", "0", "-0", "-5", "0 - 5", "5 - 10", "-1 * 5", "var n = -5; n", "parseInt('-5', 10)", "~4", "(-5) | 0",
          "-2147483647", "-2147483648", "-2147483647 - 1", "(-2147483648) | 0", "-2147483649", "-3.5"}) {
        print(engine, script, Map.of());
      }
      var held = new LinkedHashMap<String, Object>();
      held.put("Integer 5", Integer.valueOf(5));
      held.put("Integer -5", Integer.valueOf(-5));
      held.put("Long -5", Long.valueOf(-5L));
      held.put("Integer -2147483648", Integer.valueOf(Integer.MIN_VALUE));
      held.put("Long -2147483648", Long.valueOf(Integer.MIN_VALUE));
      held.put("Long -9007199254740991", Long.valueOf(-9_007_199_254_740_991L));
      held.put("Double -5.0", Double.valueOf(-5.0));
      for (var entry : held.entrySet()) {
        for (var script : new String[] {"held", "-held", "held + 1", "held - 1", "typeof held"}) {
          print(engine, script + "   [held = " + entry.getKey() + "]", script, Map.of("held", entry.getValue()));
        }
      }
    } finally {
      engine.close();
    }
  }

  private static void print(ProcessEngine engine, String script, Map<String, Object> variables) {
    print(engine, script, script, variables);
  }

  private static void print(ProcessEngine engine, String label, String script, Map<String, Object> variables) {
    var answer = new StringBuilder("PROBE | ").append(label);
    try {
      var deployment = engine.getRepositoryService().createDeployment().addString("probe.bpmn", model(script)).deploy();
      try {
        var instance = engine.getRuntimeService().startProcessInstanceByKey("Probe", variables).getId();
        answer.append(" | result ").append(stored(engine, instance, "result"));
        answer.append(" | read back ").append(stored(engine, instance, "again"));
      } finally {
        engine.getRepositoryService().deleteDeployment(deployment.getId(), true);
      }
    } catch (RuntimeException exception) {
      answer.append(" | ").append(exception.getClass().getSimpleName()).append(": ").append(exception.getMessage());
    }
    System.out.println(answer);
  }

  private static String stored(ProcessEngine engine, String instance, String name) {
    TypedValue typed = engine.getRuntimeService().getVariableTyped(instance, name);
    if (typed == null) return "absent";
    var value = typed.getValue();
    return typed.getType().getName() + " " + (value == null ? "null" : value.getClass().getName() + " " + value);
  }

  private static String model(String script) {
    return """
        <definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL"
            xmlns:camunda="http://camunda.org/schema/1.0/bpmn" targetNamespace="urn:bpmn-lean:probe">
          <process id="Probe" isExecutable="true">
            <startEvent id="Start"/>
            <sequenceFlow id="ToCompute" sourceRef="Start" targetRef="Compute"/>
            <scriptTask id="Compute" scriptFormat="javascript" camunda:resultVariable="result">
              <script><![CDATA[%s]]></script>
            </scriptTask>
            <sequenceFlow id="ToRead" sourceRef="Compute" targetRef="Read"/>
            <scriptTask id="Read" scriptFormat="javascript" camunda:resultVariable="again">
              <script>result</script>
            </scriptTask>
            <sequenceFlow id="ToHold" sourceRef="Read" targetRef="Hold"/>
            <userTask id="Hold"/>
            <sequenceFlow id="ToEnd" sourceRef="Hold" targetRef="End"/>
            <endEvent id="End"/>
          </process>
        </definitions>
        """.formatted(script);
  }
}
