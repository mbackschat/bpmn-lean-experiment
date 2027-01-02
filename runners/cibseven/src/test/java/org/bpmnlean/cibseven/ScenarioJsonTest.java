package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;

import com.fasterxml.jackson.core.JsonProcessingException;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.nio.file.Files;
import java.util.Date;
import java.util.List;
import org.bpmnlean.cibseven.ScenarioProtocol.ConditionalDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.DefinitionRef;
import org.bpmnlean.cibseven.ScenarioProtocol.DirectMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.Effect;
import org.bpmnlean.cibseven.ScenarioProtocol.EffectDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.FormField;
import org.bpmnlean.cibseven.ScenarioProtocol.IncidentDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.MessageDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.OccurrenceId;
import org.bpmnlean.cibseven.ScenarioProtocol.OpenWait;
import org.bpmnlean.cibseven.ScenarioProtocol.OperationMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.Recurrence;
import org.bpmnlean.cibseven.ScenarioProtocol.SignalDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.StringValue;
import org.bpmnlean.cibseven.ScenarioProtocol.TimerDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.UnspecifiedMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.UserTaskDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.VariableBinding;
import org.junit.Test;

/** Wire-decoder guards that must hold before typed scenario construction, and the result codec's round trip. */
public class ScenarioJsonTest {

  private static String scenarioWithInitialValue(String value) {
    return """
        {
          "kind": "scenario",
          "id": "boolean-wire",
          "profile": "profile",
          "bpmn": {"id": "bpmn", "relativePath": "process.bpmn", "sha256": "x"},
          "stimuli": [{
            "kind": "start",
            "commandId": "start",
            "instanceId": "Instance_1",
            "variables": [{"name": "decision", "value": %s}]
          }],
          "provenance": {"normativeRefs": [], "cibRevision": "r", "cibRefs": []}
        }
        """.formatted(value);
  }

  private static String scenarioCancelling(String members) {
    return scenarioWithInitialValue("{\"kind\":\"boolean\",\"value\":true}").replace(
        "}],\n  \"provenance\"",
        "}, {\"kind\":\"cancelInstance\",\"commandId\":\"cancel\",\"processInstanceId\":\"Instance_1\"" + members
            + "}],\n  \"provenance\"");
  }

  @Test
  public void readsACancellationOnlyInTheFormTheRestInterfaceCalls() throws Exception {
    var cancel = (ScenarioProtocol.CancelInstance)
        ScenarioJson.read(scenarioCancelling(",\"externallyTerminated\":true")).stimuli().getLast();
    assertEquals("Instance_1", cancel.processInstanceId());
    for (var members : List.of("", ",\"externallyTerminated\":false",
        ",\"externallyTerminated\":true,\"skipSubprocesses\":true",
        ",\"externallyTerminated\":true,\"skipCustomListeners\":true",
        ",\"externallyTerminated\":true,\"skipIoMappings\":true")) {
      assertThrows(members, JsonProcessingException.class, () -> ScenarioJson.read(scenarioCancelling(members)));
    }
  }

  private static ScenarioProtocol.StateObservation state(List<OpenWait> waits) {
    return new ScenarioProtocol.StateObservation(
        "Instance_1", ScenarioProtocol.ProcessStatus.RUNNING, 0, List.of(), null, waits);
  }

  @Test
  public void rejectsNoncanonicalNumbersAtResultAndEvidenceIngress() throws Exception {
    var state = state(List.of());
    var outcome = new ScenarioProtocol.SemanticOutcome(ScenarioProtocol.CommandOutcome.COMMITTED);
    var result = new ScenarioProtocol.ScenarioResult(
        ScenarioProtocol.SCENARIO_RESULT_KIND, "raw-wire", outcome, List.of(state), null);
    var resultJson = ScenarioJson.write(result);
    var evidenceJson = "{\"result\":" + new ObjectMapper().writeValueAsString(
        new ScenarioProtocol.CanonicalResult(outcome, List.of(state))) + "}";
    var path = Files.createTempFile("bpmn-raw-wire-", ".json");
    try {
      for (var token : List.of("1.0000000000000001", "9007199254740991.1", "1e-400", "1e400", "1.0", "1e1", "-0", "9007199254740992", "9007199254740993")) {
        assertThrows(token, JsonProcessingException.class, () -> ScenarioJson.readResult(
            resultJson.replace("\"logicalTimeMs\":0", "\"logicalTimeMs\":" + token)));
        Files.writeString(path, evidenceJson.replace("\"logicalTimeMs\":0", "\"logicalTimeMs\":" + token));
        assertThrows(token, JsonProcessingException.class, () -> ScenarioJson.readEvidenceResult(path));
        assertThrows(token, JsonProcessingException.class, () -> ScenarioJson.read(
            scenarioWithInitialValue("{\"kind\":\"integer\",\"value\":" + token + "}")));
      }
      for (var token : List.of("0", "1", "10", "9007199254740991")) {
        assertEquals(Long.parseLong(token), ((ScenarioProtocol.StateObservation)
            ScenarioJson.readResult(resultJson.replace("\"logicalTimeMs\":0", "\"logicalTimeMs\":" + token)).trace().getFirst()).logicalTimeMs());
        Files.writeString(path, evidenceJson.replace("\"logicalTimeMs\":0", "\"logicalTimeMs\":" + token));
        assertEquals(Long.parseLong(token), ((ScenarioProtocol.StateObservation)
            ScenarioJson.readEvidenceResult(path).trace().getFirst()).logicalTimeMs());
      }
    } finally {
      Files.deleteIfExists(path);
    }
  }

  @Test
  public void retainsDecodedKeyAndUnicodeRefusalAtRawScenarioIngress() throws Exception {
    for (var value : List.of(
        "{\"kind\":\"string\",\"value\":\"\\uD800\"}",
        "{\"kind\":\"string\",\"value\":\"one\",\"\\u0076alue\":\"two\"}",
        "{\"kind\":\"string\",\"value\":\"valid\",\"__proto__\":{\"polluted\":true}}")) {
      assertThrows(JsonProcessingException.class, () -> ScenarioJson.read(scenarioWithInitialValue(value)));
    }
    var unicode = ScenarioJson.read(scenarioWithInitialValue("{\"kind\":\"string\",\"value\":\"𝄞\"}"));
    assertEquals(unicode, ScenarioJson.read(ScenarioJson.writeScenario(unicode)));
  }

  @Test
  public void rejectsDuplicateObjectKeys() {
    var duplicateKind =
        """
        {
          "kind": "scenario",
          "kind": "scenario",
          "id": "scenario",
          "profile": "profile",
          "bpmn": {"id": "bpmn", "relativePath": "process.bpmn", "sha256": "x"},
          "stimuli": [],
          "provenance": {"normativeRefs": [], "cibRevision": "r", "cibRefs": []}
        }
        """;

    assertThrows(JsonProcessingException.class, () -> ScenarioJson.read(duplicateKind));
  }

  @Test
  public void rejectsMissingAndNullBooleanPayloads() {
    for (var malformed : List.of("{\"kind\":\"boolean\"}", "{\"kind\":\"boolean\",\"value\":null}")) {
      assertThrows(JsonProcessingException.class, () -> ScenarioJson.read(scenarioWithInitialValue(malformed)));
    }
  }

  /**
   * The scenario schema refuses an Integer beyond ±(2^53 − 1), a Decimal scale above 6 and a number spelled as text, and so does
   * this decoder. A Decimal coefficient past the signed 64-bit range is schema-valid but refused here, so only the
   * kernel answers its witness; a root String over 1,024 UTF-8 bytes is decoded and reaches CIB (CIB-LIM-0014).
   */
  @Test
  public void refusesOutOfDomainScalarsAndKeepsALongRootString() throws Exception {
    for (var value : List.of(
        "{\"kind\":\"integer\",\"value\":-9007199254740992}",
        "{\"kind\":\"decimal\",\"coefficient\":\"1\",\"scale\":7}",
        "{\"kind\":\"decimal\",\"coefficient\":\"9223372036854775808\",\"scale\":0}",
        "{\"kind\":\"integer\",\"value\":\"1\"}",
        "{\"kind\":\"decimal\",\"coefficient\":\"1\",\"scale\":\"0\"}")) {
      assertThrows(value, JsonProcessingException.class, () -> ScenarioJson.read(scenarioWithInitialValue(value)));
    }
    var accented = "é".repeat(600);
    var scenario = ScenarioJson.read(scenarioWithInitialValue("{\"kind\":\"string\",\"value\":\"" + accented + "\"}"));
    var start = (ScenarioProtocol.Start) scenario.stimuli().getFirst();
    assertEquals(new StringValue(accented), start.variables().getFirst().value());
  }

  @Test
  public void handsADoubleOverByItsBitsAndProjectsItBackUnchanged() throws Exception {
    for (var value : List.of(0.0, 1.5, 0.1, Double.MIN_VALUE, Double.NEGATIVE_INFINITY, Double.NaN)) {
      var bits = Long.toUnsignedString(Double.doubleToLongBits(value));
      var read = engineValueOf("{\"kind\":\"double\",\"bits\":\"" + bits + "\"}");
      assertEquals(value, read);
      assertEquals(
          new ScenarioProtocol.DoubleValue(bits),
          ScenarioVariableValueProjection.project(new CibStateQueryEvidence.ProcessVariableSnapshot("x", read)).value());
    }
    for (var bits : List.of("-1", "01", "1.5", "18446744073709551616", "9221120237041090561")) {
      assertThrows(bits, JsonProcessingException.class,
          () -> engineValueOf("{\"kind\":\"double\",\"bits\":\"" + bits + "\"}"));
    }
  }

  @Test
  public void handsADateOverByItsMillisecondsAndProjectsItBackUnchanged() throws Exception {
    for (var epochMs : List.of("0", "-1", "1798070400123", "-62135596800000", "253402300799999")) {
      var read = engineValueOf("{\"kind\":\"date\",\"epochMs\":\"" + epochMs + "\"}");
      assertEquals(new Date(Long.parseLong(epochMs)), read);
      assertEquals(
          new ScenarioProtocol.DateValue(epochMs),
          ScenarioVariableValueProjection.project(new CibStateQueryEvidence.ProcessVariableSnapshot("x", read)).value());
    }
    for (var epochMs : List.of("-0", "01", "+1", "1.5", "9223372036854775808", "")) {
      assertThrows(epochMs, JsonProcessingException.class,
          () -> engineValueOf("{\"kind\":\"date\",\"epochMs\":\"" + epochMs + "\"}"));
    }
  }

  private static Object engineValueOf(String value) throws JsonProcessingException {
    var start = (ScenarioProtocol.Start) ScenarioJson.read(scenarioWithInitialValue(value)).stimuli().getFirst();
    return ScenarioVariableValueProjection.toEngineValue(start.variables().getFirst().value());
  }

  /**
   * An Integer reaches the engine as the Java class its `carrier` names, which Java `equals` observes (CIB-CFG-0009),
   * and as `Long` when it names none, the class every retained witness was run with.
   */
  @Test
  public void handsAnIntegerOverAsItsNamedClassAndLongWhenItNamesNone() throws Exception {
    assertEquals(Long.valueOf(3), engineValueOf("{\"kind\":\"integer\",\"value\":3}"));
    assertEquals(Long.valueOf(3), engineValueOf("{\"kind\":\"integer\",\"value\":3,\"carrier\":\"long\"}"));
    assertEquals(Integer.valueOf(3), engineValueOf("{\"kind\":\"integer\",\"value\":3,\"carrier\":\"integer\"}"));
    assertEquals(Short.valueOf((short) 3), engineValueOf("{\"kind\":\"integer\",\"value\":3,\"carrier\":\"short\"}"));
    assertEquals(
        List.of(Integer.valueOf(3), Long.valueOf(3)),
        engineValueOf("{\"kind\":\"list\",\"value\":[{\"kind\":\"integer\",\"value\":3,\"carrier\":\"integer\"},"
            + "{\"kind\":\"integer\",\"value\":3}]}"));
    assertEquals(Long.valueOf(9_007_199_254_740_991L),
        engineValueOf("{\"kind\":\"integer\",\"value\":9007199254740991,\"carrier\":\"long\"}"));
    assertEquals(Integer.valueOf(Integer.MAX_VALUE),
        engineValueOf("{\"kind\":\"integer\",\"value\":2147483647,\"carrier\":\"integer\"}"));
    assertEquals(Short.valueOf(Short.MAX_VALUE), engineValueOf("{\"kind\":\"integer\",\"value\":32767,\"carrier\":\"short\"}"));
    assertEquals(Long.valueOf(-9_007_199_254_740_991L), engineValueOf("{\"kind\":\"integer\",\"value\":-9007199254740991}"));
    assertEquals(Integer.valueOf(Integer.MIN_VALUE),
        engineValueOf("{\"kind\":\"integer\",\"value\":-2147483648,\"carrier\":\"integer\"}"));
    assertEquals(Short.valueOf(Short.MIN_VALUE), engineValueOf("{\"kind\":\"integer\",\"value\":-32768,\"carrier\":\"short\"}"));
  }

  /** A number below zero is an Integer value or no wire document's, as `scripts/strict-json.ts` decides it too. */
  @Test
  public void refusesANegativeIntegerOutsideAnIntegerValue() throws Exception {
    var json = ScenarioJson.write(new ScenarioProtocol.ScenarioResult(ScenarioProtocol.SCENARIO_RESULT_KIND, "raw-wire",
        new ScenarioProtocol.SemanticOutcome(ScenarioProtocol.CommandOutcome.COMMITTED), List.of(state(List.of())), null));
    var refused = assertThrows(JsonProcessingException.class, () -> ScenarioJson.readResult(
        json.replace("\"logicalTimeMs\":0", "\"logicalTimeMs\":-1")));
    assertEquals(true, refused.getMessage().contains("negative integer outside an Integer value"));
    assertEquals(Long.valueOf(-1), engineValueOf("{\"value\":-1,\"kind\":\"integer\"}"));
  }

  /**
   * The kernel's `intClassInRange` bounds an Integer to its class, and the runner refuses the same values, an unknown
   * class and every typed null, which the kernel admits as no input either.
   */
  @Test
  public void refusesAnIntegerOutsideItsClassAnUnknownClassAndATypedNull() {
    for (var value : List.of(
        "{\"kind\":\"integer\",\"value\":2147483648,\"carrier\":\"integer\"}",
        "{\"kind\":\"integer\",\"value\":32768,\"carrier\":\"short\"}",
        "{\"kind\":\"integer\",\"value\":-2147483649,\"carrier\":\"integer\"}",
        "{\"kind\":\"integer\",\"value\":-32769,\"carrier\":\"short\"}",
        "{\"kind\":\"list\",\"value\":[{\"kind\":\"integer\",\"value\":32768,\"carrier\":\"short\"}]}",
        "{\"kind\":\"integer\",\"value\":3,\"carrier\":\"byte\"}",
        "{\"kind\":\"integer\",\"value\":3,\"carrier\":null}",
        "{\"kind\":\"null\",\"type\":\"integer\"}",
        "{\"kind\":\"null\",\"type\":\"integer\",\"carrier\":\"long\"}",
        "{\"kind\":\"null\",\"type\":\"string\"}")) {
      assertThrows(value, JsonProcessingException.class, () -> ScenarioJson.read(scenarioWithInitialValue(value)));
    }
  }

  /** A named class survives the scenario codec; an absent one stays absent rather than written as null. */
  @Test
  public void roundTripsAnIntegerClassAndWritesNoneWhenAbsent() throws Exception {
    var classed = ScenarioJson.read(scenarioWithInitialValue("{\"kind\":\"integer\",\"value\":3,\"carrier\":\"short\"}"));
    var written = ScenarioJson.writeScenario(classed);
    assertEquals(classed, ScenarioJson.read(written));
    assertEquals(true, written.contains("\"carrier\":\"short\""));
    var classless = ScenarioJson.read(scenarioWithInitialValue("{\"kind\":\"integer\",\"value\":3}"));
    assertEquals(false, ScenarioJson.writeScenario(classless).contains("carrier"));
  }

  /** The observation names no class: the engine's `Integer`, `Long` and `Short` all project to a classless Integer. */
  @Test
  public void observesAStoredIntegerWithoutItsClass() throws Exception {
    for (Object stored : List.of(Integer.valueOf(3), Long.valueOf(3), Short.valueOf((short) 3))) {
      var binding = ScenarioVariableValueProjection.project(new CibStateQueryEvidence.ProcessVariableSnapshot("n", stored));
      assertEquals(ScenarioJson.read(scenarioWithInitialValue("{\"kind\":\"integer\",\"value\":3}")).stimuli().getFirst(),
          ScenarioJson.read(scenarioWithInitialValue(new ObjectMapper().writeValueAsString(binding.value()))).stimuli().getFirst());
      assertEquals(false, new ObjectMapper().writeValueAsString(binding).contains("carrier"));
    }
  }

  /**
   * A binding's byte ceiling measures the wire form a class is part of: at the largest padding a classless List holding
   * an Integer still fits, the same List naming the Integer's class exceeds 20,480 bytes.
   */
  @Test
  public void countsAnIntegerClassInTheBindingByteCeiling() throws Exception {
    var filler = ("{\"kind\":\"string\",\"value\":\"" + "a".repeat(1000) + "\"},").repeat(19);
    java.util.function.IntFunction<String> list = (padding) -> "{\"kind\":\"list\",\"value\":[" + filler
        + "{\"kind\":\"string\",\"value\":\"" + "b".repeat(padding) + "\"},";
    int fits = -1;
    for (int padding = 0; padding <= 1024; padding++) {
      try {
        ScenarioJson.read(scenarioWithInitialValue(list.apply(padding) + "{\"kind\":\"integer\",\"value\":3}]}"));
        fits = padding;
      } catch (JsonProcessingException refused) {
        break;
      }
    }
    assertEquals(true, fits > 20 && fits < 1024);
    // `"carrier":"integer",` is 20 bytes, so the classed List fits exactly 20 bytes of padding lower.
    ScenarioJson.read(scenarioWithInitialValue(
        list.apply(fits - 20) + "{\"carrier\":\"integer\",\"kind\":\"integer\",\"value\":3}]}"));
    var classed = list.apply(fits) + "{\"carrier\":\"integer\",\"kind\":\"integer\",\"value\":3}]}";
    assertThrows(JsonProcessingException.class, () -> ScenarioJson.read(scenarioWithInitialValue(classed)));
  }

  /** Codec truth for this runner: every wait detail kind and every channel arm survives write and read. */
  @Test
  public void roundTripsEveryOpenWaitKind() throws Exception {
    var id = new OccurrenceId("Instance_1", "Element_1", 1);
    var effect = new Effect("protocol", "operation", List.of(), 1, null);
    var details = List.of(
        new UserTaskDetail(
            "Approve", null, null, List.of(), List.of("reviewers"), null, List.of(new FormField("approved", "boolean")),
            null, null, null, List.of(new VariableBinding("input", new StringValue("value")))),
        new MessageDetail(new OperationMessageChannel("Interface_1", "Operation_1", "Message_1"), false, List.of()),
        new MessageDetail(new DirectMessageChannel("Message_1"), true, List.of()),
        new MessageDetail(new UnspecifiedMessageChannel(), false, List.of()),
        new SignalDetail("Signal_1", false),
        new ConditionalDetail("amount", List.of("update"), null),
        new TimerDetail(1000, new Recurrence(60000L, null, 3L)),
        new EffectDetail(effect),
        new IncidentDetail(effect, 1, true),
        new UserTaskDetail(
            "Review", "Review the claim.", null, List.of(), List.of(), null, List.of(), null, null, null, List.of()));
    var waits = details.stream()
        .map(detail -> new OpenWait(id, new DefinitionRef("Called", null, null, null, null, null), detail))
        .toList();
    var result = new ScenarioProtocol.ScenarioResult(
        ScenarioProtocol.SCENARIO_RESULT_KIND, "wait-roundtrip",
        new ScenarioProtocol.SemanticOutcome(ScenarioProtocol.CommandOutcome.COMMITTED),
        List.of(state(waits)), null);

    var json = ScenarioJson.write(result);
    assertEquals(result, ScenarioJson.readResult(json));
    var tree = new ObjectMapper().readTree(json).at("/trace/0/openWaits");
    assertEquals("command", tree.get(0).get("input").asText());
    assertEquals(true, tree.get(5).get("input").isNull());
    assertEquals(false, tree.get(0).get("detail").has("description"));
    assertEquals("Review the claim.", tree.get(9).get("detail").get("description").asText());
  }

  /** A job's wait names its counter by `role` and an incident its subject by exactly one member (CIB-OP-0008). */
  @Test
  public void roundTripsAJobsWaitAndIncidentWithTheJobRole() throws Exception {
    var id = new OccurrenceId("Instance_1", "Element_1", 2, ScenarioProtocol.ActivationRole.JOB);
    var waits = List.of(
        new OpenWait(id, null, new ScenarioProtocol.JobDetail(ScenarioProtocol.JobPhase.BEFORE, null, 0)),
        new OpenWait(
            id, null,
            new IncidentDetail(
                new ScenarioProtocol.IncidentJobSubject(ScenarioProtocol.JobPhase.AFTER, "Flow_1", 0), 1, true)),
        new OpenWait(
            new OccurrenceId("Instance_1", "Timer_1", 1), null,
            new IncidentDetail(new ScenarioProtocol.IncidentTimerSubject(2000, null), 2, false)));
    var result = new ScenarioProtocol.ScenarioResult(
        ScenarioProtocol.SCENARIO_RESULT_KIND, "job-roundtrip",
        new ScenarioProtocol.SemanticOutcome(ScenarioProtocol.CommandOutcome.COMMITTED),
        List.of(state(waits)), null);

    var json = ScenarioJson.write(result);
    assertEquals(result, ScenarioJson.readResult(json));
    var tree = new ObjectMapper().readTree(json).at("/trace/0/openWaits");
    assertEquals("job", tree.get(0).get("id").get("role").asText());
    assertEquals("timerFire", tree.get(0).get("input").asText());
    assertEquals(
        "{\"kind\":\"job\",\"phase\":\"before\",\"flow\":null,\"dueMs\":0}", tree.get(0).get("detail").toString());
    assertEquals(
        "{\"kind\":\"incident\",\"job\":{\"phase\":\"after\",\"flow\":\"Flow_1\",\"dueMs\":0},\"generation\":1,"
            + "\"cancellable\":true}",
        tree.get(1).get("detail").toString());
    assertEquals(
        "{\"kind\":\"incident\",\"timer\":{\"deadlineMs\":2000,\"recurrence\":null},\"generation\":2,\"cancellable\":false}",
        tree.get(2).get("detail").toString());
    assertEquals(false, new ObjectMapper().valueToTree(new OccurrenceId("I", "E", 1)).has("role"));
    assertThrows(IllegalArgumentException.class, () -> new IncidentDetail(null, null, null, 1, true));
    assertThrows(IllegalArgumentException.class, () -> new ScenarioProtocol.JobDetail(ScenarioProtocol.JobPhase.BEFORE, "F", 0));
    assertThrows(IllegalArgumentException.class, () -> new ScenarioProtocol.JobDetail(ScenarioProtocol.JobPhase.AFTER, null, 0));
  }

  @Test
  public void serializesDiagnosticsWithStableFieldShape() throws Exception {
    var result =
        new ScenarioProtocol.ScenarioResult(
            ScenarioProtocol.SCENARIO_RESULT_KIND,
            "diagnostics-shape",
            new ScenarioProtocol.SemanticOutcome(
                ScenarioProtocol.CommandOutcome.COMMITTED),
            List.of(),
            new ScenarioDiagnosticsProtocol.Diagnostics(
                "2.2.0",
                "2.3.232",
                1,
                new ScenarioDiagnosticsProtocol.PhaseTimings(1, 2, 3, 4, 5, 6, 7, 8),
                new ScenarioDiagnosticsProtocol.PvmDefinitionProjection(
                    "Process_1", "StartEvent_1", List.of()),
                List.of(),
                List.of(),
                List.of(),
                List.of(),
                List.of(),
                List.of(),
                List.of(),
                ScenarioDiagnosticsProtocol.CleanupProjection.clean()));

    assertEquals(
        "{\"kind\":\"scenarioResult\",\"scenarioId\":\"diagnostics-shape\",\"outcome\":{\"kind\":\"semantic\",\"outcome\":\"committed\"},\"trace\":[],\"diagnostics\":{\"engineVersion\":\"2.2.0\",\"databaseVersion\":\"2.3.232\",\"startupNanos\":1,\"phases\":{\"deploymentNanos\":1,\"definitionProjectionNanos\":2,\"startNanos\":3,\"waitProjectionNanos\":4,\"completeNanos\":5,\"completionProjectionNanos\":6,\"cleanupNanos\":7,\"totalNanos\":8},\"pvmDefinition\":{\"processId\":\"Process_1\",\"initialActivityId\":\"StartEvent_1\",\"activities\":[]},\"stateQueries\":[],\"taskQueries\":[],\"messageSubscriptions\":[],\"timerJobs\":[],\"effectJobs\":[],\"effectExecutions\":[],\"mappingExecutions\":[],\"cleanup\":{\"deployments\":0,\"processDefinitions\":0,\"processInstances\":0,\"tasks\":0,\"jobs\":0,\"incidents\":0,\"historicProcessInstances\":0}}}",
        ScenarioJson.write(result));
  }

  /** A definition CIB selects no initial activity for carries no `initialActivityId` rather than a null one. */
  @Test
  public void omitsTheInitialActivityOfADefinitionWithoutOne() throws JsonProcessingException {
    var projection = new ScenarioDiagnosticsProtocol.PvmDefinitionProjection("Process_1", null, List.of());

    assertEquals(
        "{\"processId\":\"Process_1\",\"activities\":[]}", new ObjectMapper().writeValueAsString(projection));
  }

  /** The evidence schema requires a task's `name` as an explicit null for an unnamed User Task (run 43279665960). */
  @Test
  public void anUnnamedTaskKeepsItsNullName() throws JsonProcessingException {
    assertEquals(
        "{\"elementId\":\"Hold\",\"name\":null}",
        new ObjectMapper().writeValueAsString(new ScenarioDiagnosticsProtocol.TaskQueryTask("Hold", null)));
  }

  /** A Message whose name expression resolved to null keeps a subscription without a name (`expression-name-null`). */
  @Test
  public void aSubscriptionWithoutAResolvedNameKeepsItsNullName() throws JsonProcessingException {
    assertEquals(
        "{\"elementId\":\"Catch_Null\",\"eventName\":null,\"messageId\":\"Message_NullName\","
            + "\"processInstanceIdMatches\":true,\"executionIdPresent\":true}",
        new ObjectMapper().writeValueAsString(
            new CibStateQueryEvidence.MessageSubscription("Catch_Null", null, "Message_NullName", true, true)));
  }
}
