package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import org.junit.Test;

/**
 * An asynchronous continuation's job the kernel stands as a job of its own is an open wait on its element's job counter
 * (`ActivationRole.job`, CIB-OP-0008): a `timerFire` runs it, a failing run lowers its retries until its incident opens,
 * and a retry reopens it, a Multi-Instance body's (`<id>#multiInstanceBody`) as its element's. The witnesses are
 * `scenarios/open-rows/continuation-job-failure`; the job of a mark the kernel crosses inside the input runs inside the
 * command that left it (CIB-LIM-0139).
 */
public class CibSevenContinuationJobTest {

  private static final Path PROJECT_ROOT = Path.of("../..").toAbsolutePath().normalize();
  private static final String WITNESSES = "scenarios/open-rows/continuation-job-failure/";
  private static final String EVENT_WITNESSES = "scenarios/open-rows/event-gateway-jobs/";
  private static final String RESOURCES = "runners/cibseven/src/test/resources/org/bpmnlean/cibseven/";

  @Test
  public void runsAnAsyncBeforeJobToItsIncidentAndAgainAfterARetry() throws Exception {
    var result = run(WITNESSES + "before-job.scenario.json", CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
    assertEquals("committed", result.get("outcome").get("outcome").asText());
    assertEquals(
        List.of("job", "job", "job", "incident:1", "job", "incident:2"), details(result, "Prepare"));
    for (var wait : waits(result, "Prepare")) {
      assertEquals("job", wait.get("id").get("role").asText());
      assertEquals(1L, wait.get("id").get("activation").asLong());
    }
    assertEquals(List.of(3L, 2L, 1L, 0L, 1L, 0L), retries(result));
  }

  @Test
  public void runsAnAsyncAfterJobLeftByAUserTasksCompletion() throws Exception {
    var result = run(WITNESSES + "after-job.scenario.json", CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
    assertEquals(List.of("userTask", "job", "job", "job", "incident:1"), details(result, "Review"));
  }

  /**
   * Each input runs the job at most once (`CibSevenJobRuns`), so the effect stands through each of the three results
   * until the job's retries run out in the first incident; the retry's failure is the second, as the kernel answers.
   */
  @Test
  public void failsAnEffectsJobWhenTheContinuationItsResultReachesFails() throws Exception {
    var result = run(WITNESSES + "after-effect.scenario.json", CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
    assertEquals(
        List.of("effect", "effect", "effect", "incident:1", "effect", "incident:2"), details(result, "Charge"));
    var last = waits(result, "Charge").getLast();
    assertEquals(2L, last.get("detail").get("effect").get("failures").asLong());
  }

  @Test
  public void numbersTheJobAfterOneItsCommandRemovedAsTheElementsSecond() throws Exception {
    var result = run(WITNESSES + "removed-job.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var prepare = waits(result, "Prepare");
    assertEquals(1, prepare.size());
    assertEquals(2L, prepare.getFirst().get("id").get("activation").asLong());
    assertEquals("completed", states(result).getLast().get("status").asText());
  }

  /** CIB creates one job per outgoing flow in the flows' declaration order, the order the kernel opens them in. */
  @Test
  public void numbersAnAsyncAftersJobsInFlowOrder() throws Exception {
    var result = run(WITNESSES + "after-two-flows.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var states = states(result);
    assertEquals(List.of("Split:1", "Split:2"), names(states.get(0)));
    assertEquals(List.of("Split:1", "TaskB:1"), names(states.get(1)));
    assertEquals(List.of("TaskA:1", "TaskB:1"), names(states.get(2)));
  }

  /**
   * The start leaves the body's job, CIB's activity `Each#multiInstanceBody`, which publishes as the job wait of *Each*,
   * as the kernel's start leaves it (`Element.bodyStanding`); its firing begins both instances.
   */
  @Test
  public void publishesAMultiInstanceBodysJobAsItsElementsJobWait() throws Exception {
    var result = run(RESOURCES + "CibSevenContinuationJobTest.mi-body.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var states = states(result);
    assertEquals(List.of("Each:1"), names(states.getFirst()));
    assertEquals("job", waits(result, "Each").getFirst().get("id").get("role").asText());
    assertEquals(List.of("Each:1", "Each:2"), names(states.get(1)));
  }

  /**
   * The root's start Event marked `asyncBefore` leaves its job, a job wait on the start's own job counter with no flow, as
   * the kernel's start leaves it (`programStandingStart`, R-37); its firing begins the start.
   */
  @Test
  public void publishesARootStartsAsyncBeforeJobAsItsElementsJobWait() throws Exception {
    var result = run(RESOURCES + "CibSevenContinuationJobTest.root-start.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var states = states(result);
    assertEquals(List.of("Started:1"), names(states.getFirst()));
    var job = waits(result, "Started").getFirst();
    assertEquals("job", job.get("id").get("role").asText());
    assertEquals(1L, job.get("id").get("activation").asLong());
    assertEquals("before", job.get("detail").get("phase").asText());
    assertEquals(true, job.get("detail").get("flow").isNull());
    assertEquals(List.of("Work:1"), names(states.get(1)));
    assertEquals("completed", states.getLast().get("status").asText());
  }

  /**
   * An Event Sub-Process's start Event marked `asyncBefore` leaves its job inside the Event Sub-Process the delivery
   * entered, a job wait on the start's own job counter with no flow, as the kernel stands it
   * (`programStandingScopeStart`, R-37); the job's run begins the start (`event-subprocess-async-payload`).
   */
  @Test
  public void publishesAnEventSubProcessStartsAsyncBeforeJobAsItsElementsJobWait() throws Exception {
    var result = run(
        "scenarios/open-rows/event-subprocess-async-payload/start-marked.scenario.json",
        CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var job = waits(result, "StartEvent_Alert").stream()
        .filter(wait -> "job".equals(wait.get("id").path("role").asText()))
        .findFirst()
        .orElseThrow();
    assertEquals(1L, job.get("id").get("activation").asLong());
    assertEquals("before", job.get("detail").get("phase").asText());
    assertEquals(true, job.get("detail").get("flow").isNull());
    assertEquals(List.of("StartEvent_Alert:1", "StartEvent_Alert:1", "Wait:1"), names(states(result).get(1)));
    assertEquals(List.of("Inspect:1", "StartEvent_Alert:1", "Wait:1"), names(states(result).get(2)));
  }

  /** A called process's start Event marked `asyncBefore` leaves its job in the called instance, as a root start's does. */
  @Test
  public void publishesACalledStartsAsyncBeforeJobAsItsElementsJobWait() throws Exception {
    var result = run(RESOURCES + "CibSevenContinuationJobTest.called-start.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    assertEquals(List.of("CalleeStarted:1"), names(states(result).getFirst()));
    var job = waits(result, "CalleeStarted").getFirst();
    assertEquals("job", job.get("id").get("role").asText());
    assertEquals("before", job.get("detail").get("phase").asText());
  }

  /**
   * A start Event's `asyncAfter` leaves its job on the flow it leaves by, as an Activity's (`elementJobAfter`, R-37), so the
   * start answers as the kernel stands it although admission still refuses the mark (`job.asynchronous.start`).
   */
  @Test
  public void publishesAStartsAsyncAfterJobOnItsFlow() throws Exception {
    var result = run(
        "scenarios/open-rows/start-before-job/after-marked.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    assertEquals(List.of("Start_Received:1"), names(states(result).getFirst()));
    var job = waits(result, "Start_Received").getFirst();
    assertEquals("job", job.get("id").get("role").asText());
    assertEquals("after", job.get("detail").get("phase").asText());
    assertEquals("Flow_Received_Register", job.get("detail").get("flow").asText());
    assertEquals(List.of("Register:1"), names(states(result).get(1)));
  }

  /** The start releases each instance's job in creation order, so both instances' User Tasks open in it. */
  @Test
  public void releasesAMultiInstanceInstancesJobsInsideTheCommandThatLeftThem() throws Exception {
    var result =
        run(RESOURCES + "CibSevenContinuationJobTest.mi-instance.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    assertEquals(List.of("Each:1", "Each:2"), names(states(result).getFirst()));
  }

  /**
   * The body's job runs both instances' delegates; the second's technical failure fails the job, which CIB records
   * (CIB-EXT-0026): the job stands after its failed run, one retry fewer, where the kernel keeps the second instance's
   * effect wait, one retry fewer (CIB-EXT-0049).
   */
  @Test
  public void failsABodysJobWhenADelegateItsRunReachesFails() throws Exception {
    var result =
        run(WITNESSES + "multi-instance-body-failure.scenario.json", CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
    var start = result.get("trace").get(1);
    assertEquals("start", start.get("commandId").asText());
    assertEquals("committed", start.get("outcome").asText());
    assertEquals(List.of("job", "job"), details(result, "Notify"));
    for (var wait : waits(result, "Notify")) {
      assertEquals("job", wait.get("id").get("role").asText());
    }
    assertEquals(List.of(3L, 2L), retries(result));
  }

  /**
   * The retry cycle moves the effect's job a minute past its failed run, so a result half way there names a job CIB's
   * executor cannot acquire yet: the runner rejects it, as the kernel refuses it (`job-not-due`), and runs the job never.
   */
  @Test
  public void rejectsAnEffectResultBeforeItsJobIsDue() throws Exception {
    var result =
        run(RESOURCES + "CibSevenContinuationJobTest.early-effect-result.json", CibEffectExecutionSchedule.INCIDENT_REPORT_RETRY_SUCCESS);
    var early = new ArrayList<String>();
    for (var observation : result.get("trace")) {
      if ("charge-succeeds-1-early".equals(observation.path("commandId").asText())) {
        early.add(observation.get("outcome").asText());
      }
    }
    assertEquals(List.of("rejected"), early);
  }

  /**
   * An `asyncAfter` with no outgoing flow leaves CIB's `activity-end` job, which stores no transition: it publishes as
   * the kernel's `finish` job wait, and its run completes the Sub-Process and the instance (R-03).
   */
  @Test
  public void publishesAnActivityEndJobAsAFinishJobWhoseRunEndsThePath() throws Exception {
    var result = run(WITNESSES + "finish-job.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var job = waits(result, "Review").getLast();
    assertEquals("job", job.get("id").get("role").asText());
    assertEquals("finish", job.get("detail").get("phase").asText());
    assertEquals(true, job.get("detail").get("flow").isNull());
    assertEquals("completed", states(result).getLast().get("status").asText());
  }

  /**
   * An intermediate catch's `asyncBefore` and `asyncAfter` jobs publish as its job waits, numbered on its job counter in
   * creation order, and an End's `asyncAfter` as its `finish` job (R-08, R-09).
   */
  @Test
  public void publishesAnEventsMarksAsJobsOnItsJobCounter() throws Exception {
    var numbering = run(EVENT_WITNESSES + "numbering.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var jobs = waits(numbering, "Catch").stream()
        .filter(wait -> "job".equals(wait.get("id").path("role").asText()))
        .map(wait -> wait.get("id").get("activation").asLong() + ":" + wait.get("detail").get("phase").asText())
        .distinct()
        .toList();
    assertEquals(List.of("1:before", "2:after"), jobs);
    assertEquals("completed", states(numbering).getLast().get("status").asText());
    var end = run(EVENT_WITNESSES + "end-after-scopes.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var finish = waits(end, "InnerEnd").getLast();
    assertEquals("job", finish.get("id").get("role").asText());
    assertEquals("finish", finish.get("detail").get("phase").asText());
    assertEquals("completed", states(end).getLast().get("status").asText());
  }

  @Test
  public void publishesABoundarysAndAGatewaysMarksAsJobsOnTheirJobCounters() throws Exception {
    var boundary =
        run(EVENT_WITNESSES + "boundary-after-interrupting.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var abort = waits(boundary, "Abort").stream()
        .filter(wait -> "job".equals(wait.get("id").path("role").asText()))
        .map(wait -> wait.get("id").get("activation").asLong() + ":" + wait.get("detail").get("phase").asText())
        .distinct()
        .toList();
    assertEquals(List.of("1:after"), abort);
    assertEquals("completed", states(boundary).getLast().get("status").asText());
    var join =
        run(EVENT_WITNESSES + "parallel-join-before-after.scenario.json", CibEffectExecutionSchedule.PLAIN_SUCCESS);
    var jobs = waits(join, "Join").stream()
        .map(wait -> wait.get("id").get("activation").asLong() + ":" + wait.get("detail").get("phase").asText())
        .distinct()
        .toList();
    assertEquals(List.of("1:before", "2:before", "3:after"), jobs);
    assertEquals("completed", states(join).getLast().get("status").asText());
  }

  private static JsonNode run(String scenario, CibEffectExecutionSchedule schedule) throws Exception {
    try (var runner = CibSevenScenarioRunner.create()) {
      var result = runner.run(ScenarioJson.read(PROJECT_ROOT.resolve(scenario)), PROJECT_ROOT, schedule);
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

  private static List<JsonNode> waits(JsonNode result, String elementId) {
    var found = new ArrayList<JsonNode>();
    for (var state : states(result)) {
      for (var wait : state.get("openWaits")) {
        if (elementId.equals(wait.get("id").get("elementId").asText())) {
          found.add(wait);
        }
      }
    }
    return found;
  }

  /** Each state's wait at the element by its kind, an incident with its generation. */
  private static List<String> details(JsonNode result, String elementId) {
    return waits(result, elementId).stream()
        .map(wait -> wait.get("detail"))
        .map(detail -> "incident".equals(detail.get("kind").asText())
            ? "incident:" + detail.get("generation").asLong()
            : detail.get("kind").asText())
        .toList();
  }

  private static List<String> names(JsonNode state) {
    var names = new ArrayList<String>();
    for (var wait : state.get("openWaits")) {
      names.add(wait.get("id").get("elementId").asText() + ":" + wait.get("id").get("activation").asLong());
    }
    return names;
  }

  /** The job's retries after each command, from the incident diagnostics. */
  private static List<Long> retries(JsonNode result) {
    var retries = new ArrayList<Long>();
    for (var snapshot : result.get("diagnostics").get("incidentJobs")) {
      for (var job : snapshot.get("jobs")) {
        retries.add(job.get("retries").asLong());
      }
    }
    return retries;
  }
}
