package org.bpmnlean.cibseven;

import static org.bpmnlean.cibseven.ScenarioProtocol.CommandOutcome.COMMITTED;
import static org.bpmnlean.cibseven.ScenarioProtocol.CommandOutcome.REJECTED;

import java.util.Date;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import org.bpmnlean.cibseven.CibSevenOpenWaitProjector.AddresslessHandle;
import org.bpmnlean.cibseven.CibSevenOpenWaitProjector.ExternalTaskHandle;
import org.bpmnlean.cibseven.CibSevenOpenWaitProjector.JobHandle;
import org.bpmnlean.cibseven.CibSevenOpenWaitProjector.ProjectedWait;
import org.bpmnlean.cibseven.CibSevenOpenWaitProjector.SubscriptionHandle;
import org.bpmnlean.cibseven.CibSevenOpenWaitProjector.TaskHandle;
import org.bpmnlean.cibseven.ScenarioDiagnosticsProtocol.EffectExecutionSnapshot;
import org.bpmnlean.cibseven.ScenarioProtocol.BusinessFailure;
import org.bpmnlean.cibseven.ScenarioProtocol.CancelIncidentProcess;
import org.bpmnlean.cibseven.ScenarioProtocol.CancelInstance;
import org.bpmnlean.cibseven.ScenarioProtocol.Command;
import org.bpmnlean.cibseven.ScenarioProtocol.CommandOutcome;
import org.bpmnlean.cibseven.ScenarioProtocol.CompleteUserTask;
import org.bpmnlean.cibseven.ScenarioProtocol.Deliver;
import org.bpmnlean.cibseven.ScenarioProtocol.EffectDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.EffectResult;
import org.bpmnlean.cibseven.ScenarioProtocol.EffectSuccess;
import org.bpmnlean.cibseven.ScenarioProtocol.IncidentDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.JobDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.MessageDelivery;
import org.bpmnlean.cibseven.ScenarioProtocol.MessageDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.RemoveVariables;
import org.bpmnlean.cibseven.ScenarioProtocol.RetryIncident;
import org.bpmnlean.cibseven.ScenarioProtocol.SetVariables;
import org.bpmnlean.cibseven.ScenarioProtocol.SignalDelivery;
import org.bpmnlean.cibseven.ScenarioProtocol.SignalDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.TechnicalFailure;
import org.bpmnlean.cibseven.ScenarioProtocol.TimerDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.TimerFire;
import org.bpmnlean.cibseven.ScenarioProtocol.UnspecifiedMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.UserTaskDetail;
import org.cibseven.bpm.engine.MismatchingMessageCorrelationException;
import org.cibseven.bpm.engine.ProcessEngine;
import org.cibseven.bpm.engine.ProcessEngineException;
import org.cibseven.bpm.engine.impl.ProcessEngineImpl;
import org.cibseven.bpm.engine.impl.bpmn.parser.DefaultFailedJobParseListener;
import org.cibseven.bpm.engine.impl.bpmn.parser.FailedJobRetryConfiguration;
import org.cibseven.bpm.engine.impl.persistence.entity.JobEntity;
import org.cibseven.bpm.engine.impl.util.ClockUtil;
import org.cibseven.bpm.engine.runtime.MessageCorrelationResult;

/**
 * Executes the five scenario inputs against one engine instance. Every input names an occurrence; the executor
 * resolves it against the projected open waits, so an input whose occurrence is not open with a matching wait kind is
 * rejected without touching the engine, the same identity rule the canonical trace publishes; so is a Message
 * correlation CIB finds no single target for ({@link #deliver}).
 */
final class CibSevenCommandExecutor {

  private static final String DELETE_REASON = "bpmn-lean-incident-root-cancellation";
  private static final String INSTANCE_DELETE_REASON = "bpmn-lean-instance-cancellation";
  private static final int MAX_RELEASES = 1000;
  private static final String WORKER_ID = "bpmn-lean-runner";
  /** Any positive lock: the report follows at once, and CIB checks a report's worker, not the lock's expiry. */
  private static final long LOCK_DURATION_MS = 60_000L;

  private final ProcessEngine engine;
  private final CibSevenJobRuns jobs;
  private final CibSevenStateProjector projector;
  private final CibSevenScriptedEffect effects;
  private final CibEffectExecutionSchedule schedule;
  private final boolean incidentsEnabled;
  private final boolean incidentsCancellable;
  private final Date logicalEpoch;

  CibSevenCommandExecutor(
      ProcessEngine engine,
      CibSevenJobRuns jobs,
      CibSevenStateProjector projector,
      CibSevenScriptedEffect effects,
      CibEffectExecutionSchedule schedule,
      ScenarioProtocol.Options options,
      Date logicalEpoch) {
    this.engine = engine;
    this.jobs = jobs;
    this.projector = projector;
    this.effects = effects;
    this.schedule = schedule;
    this.incidentsEnabled = options.incidentsEnabled();
    this.incidentsCancellable = options.incidentsCancellable();
    this.logicalEpoch = logicalEpoch;
  }

  /**
   * Runs the job of every mark the kernel crosses inside the input (CIB-LIM-0139), as part of the command that left it:
   * CIB stands each such mark as a job (CIB-EXT-0027) no stimulus names, and the kernel's committed state is CIB's once
   * those jobs have run, unauthenticated as CIB's job executor runs them. A job a release leaves is released in turn,
   * at most `MAX_RELEASES` in one command, a bound no reviewed model reaches. A release that fails is recorded as CIB's
   * job executor records it (CIB-EXT-0026): CIB rolls the run back and lowers the job's retries in a command of its own,
   * opening the failed-job incident at zero, and the command commits; the failed job then stands as a job wait a
   * scenario's stimulus runs, never released again (`CibSevenOpenWaitProjector#crossedJobs`). The kernel fails the effect on
   * its own wait instead (CIB-EXT-0049), a classified disagreement.
   */
  void releaseCrossed(String engineRootId, String stableRootId) {
    var management = engine.getManagementService();
    for (var released = 0; ; released++) {
      var crossed = projector.crossedJobs(engineRootId, stableRootId).stream()
          .filter(id -> management.createJobQuery().jobId(id).executable().count() == 1)
          .toList();
      if (crossed.isEmpty()) {
        return;
      }
      if (released == MAX_RELEASES) {
        throw new IllegalStateException("More than " + MAX_RELEASES + " crossed marks' jobs in one command");
      }
      var jobId = crossed.getFirst();
      // `crossedJobs` reads no job that failed before, so this run is the job's first.
      var before = management.createJobQuery().jobId(jobId).singleResult().getRetries();
      try {
        jobs.execute(jobId);
      } catch (RuntimeException failure) {
        CibSevenEngineScenarioRunner.requireNoIntegrityViolation(failure);
        if (!incidentsEnabled) {
          throw new IllegalStateException("A failing crossed mark's job needs the scenario's options.incidents", failure);
        }
        var after = management.createJobQuery().jobId(jobId).singleResult();
        if (!lowered(after, before, true)) {
          throw new IllegalStateException("CIB did not decrement the failed job " + jobId + " of a crossed mark", failure);
        }
        requireIncidentAtZero(after.getProcessInstanceId(), jobId, after.getRetries());
      }
    }
  }

  record Execution(CommandOutcome outcome, EffectExecutionSnapshot evidence) {
    static Execution of(CommandOutcome outcome) {
      return new Execution(outcome, null);
    }
  }

  private ProjectedWait open(String engineRootId, String stableRootId, ScenarioProtocol.OccurrenceId occurrence) {
    return projector.openWaits(engineRootId, stableRootId).stream()
        .filter(wait -> wait.openWait().id().equals(occurrence))
        .findFirst()
        .orElse(null);
  }

  Execution command(String engineRootId, String stableRootId, Command command) {
    if (command.processInstanceId() != null) {
      return instanceVariables(engineRootId, stableRootId, command);
    }
    var wait = open(engineRootId, stableRootId, command.occurrence());
    if (wait == null) {
      return Execution.of(REJECTED);
    }
    var detail = wait.openWait().detail();
    return switch (command.action()) {
      case CompleteUserTask complete -> {
        if (!(detail instanceof UserTaskDetail) || !(wait.handle() instanceof TaskHandle task)) {
          yield Execution.of(REJECTED);
        }
        engine.getTaskService().complete(task.taskId(), ScenarioVariableBindings.toEngineMap(complete.values()));
        yield Execution.of(COMMITTED);
      }
      case RetryIncident retry -> {
        if (!(detail instanceof IncidentDetail incident) || incident.generation() != retry.generation() ||
            !(wait.handle() instanceof JobHandle job)) {
          yield Execution.of(REJECTED);
        }
        engine.getManagementService().setJobRetries(job.jobId(), 1);
        yield Execution.of(COMMITTED);
      }
      case CancelIncidentProcess cancel -> {
        if (!(detail instanceof IncidentDetail incident) || incident.generation() != cancel.generation() ||
            !incidentsCancellable) {
          yield Execution.of(REJECTED);
        }
        engine.getRuntimeService().deleteProcessInstance(engineRootId, DELETE_REASON, false, true);
        yield Execution.of(COMMITTED);
      }
      case SetVariables set -> setVariables(executionOf(wait), set);
      case RemoveVariables remove -> removeVariables(executionOf(wait), remove);
    };
  }

  private Execution setVariables(String executionId, SetVariables set) {
    engine.getRuntimeService().setVariables(executionId, ScenarioVariableBindings.toEngineMap(set.values()));
    return Execution.of(COMMITTED);
  }

  private Execution removeVariables(String executionId, RemoveVariables remove) {
    engine.getRuntimeService().removeVariables(executionId, remove.names());
    return Execution.of(COMMITTED);
  }

  /**
   * A variable command at a process instance acts on CIB's own execution of that instance, whose identifier is the
   * instance's. An identity no running instance has is `rejected`, as for a cancellation; CIB would answer that it finds no
   * such execution.
   */
  private Execution instanceVariables(String engineRootId, String stableRootId, Command command) {
    var target = running(engineRootId, stableRootId, command.processInstanceId());
    if (target == null) {
      return Execution.of(REJECTED);
    }
    return switch (command.action()) {
      case SetVariables set -> setVariables(target.engineId(), set);
      case RemoveVariables remove -> removeVariables(target.engineId(), remove);
      case CompleteUserTask complete -> throw instanceAction(complete);
      case RetryIncident retry -> throw instanceAction(retry);
      case CancelIncidentProcess cancel -> throw instanceAction(cancel);
    };
  }

  private static IllegalArgumentException instanceAction(ScenarioProtocol.CommandAction action) {
    return new IllegalArgumentException("No process instance takes " + action);
  }

  /**
   * Deletes exactly the instance the stimulus names, with CIB's own effect on the instances above and below it: a called
   * instance is never exchanged for its root. An identity no running instance has is `rejected`, as an unknown
   * occurrence is; CIB would answer that it finds no such instance.
   */
  Execution cancelInstance(String engineRootId, String stableRootId, CancelInstance cancel) {
    var target = running(engineRootId, stableRootId, cancel.processInstanceId());
    if (target == null) {
      return Execution.of(REJECTED);
    }
    engine.getRuntimeService().deleteProcessInstance(target.engineId(), INSTANCE_DELETE_REASON, false, true);
    return Execution.of(COMMITTED);
  }

  /** The running instance `stableId` names, the root or a called one, or null. */
  private CibSevenOccurrences.Instance running(String engineRootId, String stableRootId, String stableId) {
    return projector.occurrences().running(engineRootId, stableRootId).stream()
        .filter(instance -> instance.stableId().equals(stableId))
        .findFirst()
        .orElse(null);
  }

  private String executionOf(ProjectedWait wait) {
    return switch (wait.handle()) {
      case TaskHandle task -> engine.getTaskService().createTaskQuery().taskId(task.taskId()).singleResult()
          .getExecutionId();
      case SubscriptionHandle subscription -> subscription.executionId();
      case AddresslessHandle addressless -> addressless.executionId();
      case JobHandle job -> engine.getManagementService().createJobQuery().jobId(job.jobId()).singleResult()
          .getExecutionId();
      case ExternalTaskHandle external -> engine.getExternalTaskService().createExternalTaskQuery()
          .externalTaskId(external.externalTaskId()).singleResult().getExecutionId();
    };
  }

  /**
   * A delivery matches its wait's channel exactly. An unspecified delivery signals the execution waiting at an
   * addressless Receive Task (`CIB-OP-0011`); CIB would also accept the signal at a Message-addressed task, which
   * `CIB-INT-0004` refuses instead.
   *
   * <p>The delivery's variables travel with CIB's own delivery call, which installs them (CIB-EXT-0025). Its criteria
   * correlate the Message within the addressed occurrence's instance ({@link CibSevenCriteria}), and CIB must then have
   * delivered to that occurrence. A correlation CIB matches to no execution, or to several, is `rejected`: CIB throws
   * `MismatchingMessageCorrelationException` while it selects the target (`CorrelateMessageCmd.java:86-88`,
   * `DefaultCorrelationHandler.java:46-53`), before it triggers anything, so the input changed no state. A payload
   * fills the catch's Data Output, which CIB never parses (CIB-LIM-0013): CIB's Message carries only variables, so the
   * payload has no CIB form and is not sent. Local and triggered-scope variables travel only with a correlation
   * (`MessageCorrelationBuilderImpl.java:179-193`), so a delivery carrying them correlates even without criteria; an
   * addressless Receive Task's signal and a Signal delivery have no form for them.
   */
  Execution deliver(String engineRootId, String stableRootId, Deliver deliver) {
    var wait = open(engineRootId, stableRootId, deliver.occurrence());
    if (wait == null) {
      return Execution.of(REJECTED);
    }
    var runtime = engine.getRuntimeService();
    var variables = ScenarioVariableBindings.toEngineMap(deliver.declaredVariables());
    var scoped = !deliver.declaredLocalVariables().isEmpty() || !deliver.declaredTriggeredScopeVariables().isEmpty();
    var criteria = deliver.declaredCorrelation();
    return switch (deliver.trigger()) {
      case MessageDelivery message -> {
        if (!(wait.openWait().detail() instanceof MessageDetail detail) || !detail.channel().equals(message.channel())) {
          yield Execution.of(REJECTED);
        }
        var delivered = true;
        switch (wait.handle()) {
          case AddresslessHandle addressless when message.channel() instanceof UnspecifiedMessageChannel -> {
            if (!criteria.isEmpty() || scoped) {
              throw new IllegalStateException(
                  "Criteria or scoped variables on an addressless Receive Task have no CIB form");
            }
            runtime.signal(addressless.executionId(), variables);
          }
          case SubscriptionHandle subscription -> {
            var engineInstance = engineInstanceOf(subscription);
            if (criteria.isEmpty() && !scoped) {
              runtime.messageEventReceived(subscription.eventName(), subscription.executionId(), variables);
            } else {
              delivered = correlate(engineRootId, stableRootId, deliver, subscription, engineInstance, variables);
            }
            if (delivered) {
              projector.occurrences().delivered(
                  engineInstance,
                  deliver.occurrence().elementId(),
                  subscription.subscriptionId(),
                  runtime.createEventSubscriptionQuery()
                          .eventSubscriptionId(subscription.subscriptionId())
                          .count()
                      == 1);
            }
          }
          default -> throw new IllegalStateException("Message wait without a deliverable handle");
        }
        yield Execution.of(delivered ? COMMITTED : REJECTED);
      }
      case SignalDelivery signal -> {
        if (!(wait.openWait().detail() instanceof SignalDetail detail)
            || !(wait.handle() instanceof SubscriptionHandle subscription)
            || !detail.name().equals(signalName(signal, subscription))) {
          yield Execution.of(REJECTED);
        }
        if (!criteria.isEmpty() || scoped) {
          throw new IllegalStateException("Criteria or scoped variables on a Signal delivery have no CIB form");
        }
        runtime.signalEventReceived(subscription.eventName(), subscription.executionId(), variables);
        yield Execution.of(COMMITTED);
      }
    };
  }

  /**
   * Correlates the delivery's Message by its criteria within the subscription's instance; false when CIB matches no
   * execution or several. The criteria cannot name another instance than the addressed one, and CIB must deliver to the
   * addressed execution; anything else is a delivery CIB cannot make as addressed, a harness failure.
   */
  private boolean correlate(
      String engineRootId,
      String stableRootId,
      Deliver deliver,
      SubscriptionHandle subscription,
      String engineInstance,
      Map<String, Object> variables) {
    var instances = projector.occurrences().running(engineRootId, stableRootId);
    var builder = engine.getRuntimeService().createMessageCorrelation(subscription.eventName())
        .processInstanceId(engineInstance);
    CibSevenCriteria.apply(builder, deliver.declaredCorrelation(), stableId -> {
      if (!stableId.equals(deliver.occurrence().processInstanceId())) {
        throw new IllegalStateException("A process instance criterion naming another instance has no CIB form");
      }
      return instances.stream()
          .filter(instance -> instance.stableId().equals(stableId))
          .map(CibSevenOccurrences.Instance::engineId)
          .findFirst()
          .orElse(null);
    });
    MessageCorrelationResult result;
    try {
      builder.setVariables(variables);
      // Only a non-empty list reaches CIB, so a delivery without them correlates exactly as before.
      if (!deliver.declaredLocalVariables().isEmpty()) {
        builder.setVariablesLocal(ScenarioVariableBindings.toEngineMap(deliver.declaredLocalVariables()));
      }
      if (!deliver.declaredTriggeredScopeVariables().isEmpty()) {
        builder.setVariablesToTriggeredScope(
            ScenarioVariableBindings.toEngineMap(deliver.declaredTriggeredScopeVariables()));
      }
      result = builder.correlateWithResult();
    } catch (MismatchingMessageCorrelationException noSingleTarget) {
      return false;
    }
    if (result.getExecution() == null || !subscription.executionId().equals(result.getExecution().getId())) {
      throw new IllegalStateException("CIB correlated the Message to another execution than the addressed one");
    }
    return true;
  }

  /** The name CIB addresses a Signal delivery by: its own, or the one its QName names in the waiting instance's model. */
  private String signalName(SignalDelivery signal, SubscriptionHandle subscription) {
    if (signal.name() != null) {
      return signal.name();
    }
    var runtime = engine.getRuntimeService();
    var instanceId = runtime.createExecutionQuery().executionId(subscription.executionId()).singleResult()
        .getProcessInstanceId();
    var definitionId = runtime.createProcessInstanceQuery().processInstanceId(instanceId).singleResult()
        .getProcessDefinitionId();
    return CibSevenModelAddresses.signalName(
        engine.getRepositoryService().getBpmnModelInstance(definitionId), signal.signalRef());
  }

  /**
   * Advances the controlled clock to the firing's time (`at`, else the deadline), never backwards, and executes the
   * job only after the engine's executable query admits it. A job is executable before the clock moves only when its
   * deadline is not after the current clock (a zero or past Timer, PC-TIMER-01); any other executable job is a
   * harness defect. A firing that fails runs the Timer job once, as CIB's job executor would (CIB-EXT-0026): CIB rolls
   * its work back and lowers its retries in a command of its own (`FailedJobListener`, `DefaultJobRetryCmd.java:82-91`),
   * opening its failed-job incident at zero, and a cycle's first failure creates the next cycle's job
   * (`RepeatingFailedJobListener.java:57-70`); the input itself commits.
   */
  Execution timerFire(String engineRootId, String stableRootId, TimerFire fire) {
    var wait = open(engineRootId, stableRootId, fire.occurrence());
    var nowMs = ClockUtil.getCurrentTime().getTime() - logicalEpoch.getTime();
    if (wait != null && wait.openWait().detail() instanceof JobDetail jobDetail) {
      return runContinuation(wait, jobDetail, fire, nowMs);
    }
    if (wait == null
        || !(wait.openWait().detail() instanceof TimerDetail detail)
        || detail.deadlineMs() != fire.logicalTimeMs()
        || !(wait.handle() instanceof JobHandle job)
        || fire.firedAtMs() < fire.logicalTimeMs()
        || fire.firedAtMs() < nowMs) {
      return Execution.of(REJECTED);
    }
    var management = engine.getManagementService();
    if (management.createJobQuery().jobId(job.jobId()).executable().count() != 0
        && detail.deadlineMs() > nowMs) {
      throw new IllegalStateException("Timer job was executable before the controlled clock reached its due date");
    }
    ClockUtil.setCurrentTime(new Date(logicalEpoch.getTime() + fire.firedAtMs()));
    if (management.createJobQuery().jobId(job.jobId()).executable().count() != 1) {
      throw new IllegalStateException("Timer job was not executable when the controlled clock reached its due date");
    }
    var before = timerJobs(job);
    var unfired = management.createJobQuery().jobId(job.jobId()).singleResult();
    var retries = unfired.getRetries();
    var first = unfired.getExceptionMessage() == null;
    try {
      jobs.execute(job.jobId());
    } catch (RuntimeException failure) {
      CibSevenEngineScenarioRunner.requireNoIntegrityViolation(failure);
      // Without the profile's incident creation the failing job's lifecycle is not CIB-EXT-0026's, so the scenario
      // must declare it rather than answer a rollback no cibseven profile selects.
      if (!incidentsEnabled) {
        throw new IllegalStateException("A failing Timer job needs the scenario's options.incidents", failure);
      }
      var failed = management.createJobQuery().jobId(job.jobId()).singleResult();
      if (!lowered(failed, retries, first)) {
        throw new IllegalStateException("CIB did not decrement the failed Timer job", failure);
      }
      var followers = timerJobs(job).stream().filter(id -> !before.contains(id)).toList();
      projector.occurrences().timerFailed(job.engineInstanceId(), job.elementId(), job.jobId(), followers);
      return Execution.of(COMMITTED);
    }
    var successors = timerJobs(job).stream().filter(id -> !before.contains(id)).toList();
    projector.occurrences().timerFired(job.engineInstanceId(), job.elementId(), job.jobId(), successors);
    return Execution.of(COMMITTED);
  }

  /**
   * Runs an asynchronous continuation's job once, as CIB's job executor would (CIB-EXT-0026): a run that fails rolls
   * its work back and lowers the job's retries in a command of its own (`FailedJobListener`,
   * `DefaultJobRetryCmd.java:82-91`), opening the failed-job incident at zero; the input itself commits.
   */
  private Execution runContinuation(ProjectedWait wait, JobDetail detail, TimerFire fire, long nowMs) {
    if (!(wait.handle() instanceof JobHandle job)
        || detail.dueMs() != fire.logicalTimeMs()
        || fire.firedAtMs() < fire.logicalTimeMs()
        || fire.firedAtMs() < nowMs) {
      return Execution.of(REJECTED);
    }
    ClockUtil.setCurrentTime(new Date(logicalEpoch.getTime() + fire.firedAtMs()));
    var management = engine.getManagementService();
    var unrun = management.createJobQuery().jobId(job.jobId()).singleResult();
    var before = unrun.getRetries();
    var first = unrun.getExceptionMessage() == null;
    try {
      jobs.execute(job.jobId());
    } catch (RuntimeException failure) {
      CibSevenEngineScenarioRunner.requireNoIntegrityViolation(failure);
      if (!incidentsEnabled) {
        throw new IllegalStateException("A failing continuation job needs the scenario's options.incidents", failure);
      }
      var failed = management.createJobQuery().jobId(job.jobId()).singleResult();
      if (!lowered(failed, before, first)) {
        throw new IllegalStateException("CIB did not decrement the failed continuation job", failure);
      }
    }
    return Execution.of(COMMITTED);
  }

  /** The Timer jobs of the fired job's element in its instance. */
  private List<String> timerJobs(JobHandle job) {
    return engine.getManagementService().createJobQuery().processInstanceId(job.engineInstanceId()).timers().list()
        .stream()
        .filter(candidate -> job.elementId().equals(
            engine.getManagementService().createJobDefinitionQuery()
                .jobDefinitionId(candidate.getJobDefinitionId()).singleResult().getActivityId()))
        .map(org.cibseven.bpm.engine.runtime.Job::getId)
        .toList();
  }

  /** The engine process instance an event subscription belongs to. */
  private String engineInstanceOf(SubscriptionHandle subscription) {
    return engine.getRuntimeService().createEventSubscriptionQuery()
        .eventSubscriptionId(subscription.subscriptionId()).singleResult().getProcessInstanceId();
  }

  /**
   * Gives an open effect the stimulus's outcome, by the kind of the work that stands it: an external task takes its
   * worker's report ({@link #externalTaskResult}); a job is executed once, one kernel input per execution, where a
   * technical failure lowers its retries and opens the failed-job incident at zero, and needs the scenario's
   * `options.incidents`.
   */
  Execution effectResult(String engineRootId, String stableRootId, EffectResult result) {
    var waits = projector.openWaits(engineRootId, stableRootId).stream()
        .filter(candidate -> candidate.openWait().id().equals(result.occurrence()))
        .toList();
    if (waits.isEmpty() || !(waits.getFirst().openWait().detail() instanceof EffectDetail)) {
      return Execution.of(REJECTED);
    }
    var wait = waits.getFirst();
    if (wait.handle() instanceof ExternalTaskHandle external) {
      if (waits.size() != 1) {
        throw new IllegalStateException(waits.size() + " open waits at " + result.occurrence());
      }
      return externalTaskResult(external, result);
    }
    if (!(wait.handle() instanceof JobHandle job)) {
      return Execution.of(REJECTED);
    }
    var management = engine.getManagementService();
    var unrun = management.createJobQuery().jobId(job.jobId()).singleResult();
    // A retry cycle moves a failed run's job (`DefaultJobRetryCmd.java:119`), which CIB's job executor acquires only
    // once due, so no result for it exists earlier; the kernel refuses one too (`job-not-due`).
    if (unrun.getDuedate() != null && unrun.getDuedate().after(ClockUtil.getCurrentTime())) {
      return Execution.of(REJECTED);
    }
    var initialRetries = unrun.getRetries();
    var first = unrun.getExceptionMessage() == null;
    Long retriesAfterFirstFailure = null;
    effects.arm(result.occurrence().elementId(), result.outcome());
    try {
      if (result.outcome() instanceof TechnicalFailure) {
        if (!incidentsEnabled) {
          throw new IllegalStateException("A technical failure needs the scenario's options.incidents");
        }
        retriesAfterFirstFailure = failOnce(job, initialRetries, first);
      } else {
        retriesAfterFirstFailure = executeToCompletion(job, initialRetries, first);
      }
    } finally {
      effects.disarm();
    }
    return new Execution(
        COMMITTED,
        new EffectExecutionSnapshot(
            result.commandId(),
            schedule.wireValue(),
            effects.invocations(),
            effects.mutations(),
            initialRetries,
            retriesAfterFirstFailure));
  }

  /**
   * Locks the one external task and reports as its worker: a success completes it, the outputs as the variables CIB
   * writes outward from the task, and a business failure reports a BPMN Error with them. A technical failure is
   * refused: CIB's `handleFailure` takes the worker's absolute retry count, which the scenario form does not state.
   */
  private Execution externalTaskResult(ExternalTaskHandle external, EffectResult result) {
    var tasks = engine.getExternalTaskService();
    switch (result.outcome()) {
      case EffectSuccess success -> {
        lock(external);
        tasks.complete(external.externalTaskId(), WORKER_ID, ScenarioVariableBindings.toEngineMap(success.outputs()));
      }
      case BusinessFailure failure -> {
        lock(external);
        tasks.handleBpmnError(
            external.externalTaskId(), WORKER_ID, failure.code(), failure.message(),
            ScenarioVariableBindings.toEngineMap(failure.outputs()));
      }
      case TechnicalFailure ignored ->
          throw new IllegalStateException(
              "An external task's technical failure needs the worker's retry count, which the scenario does not state");
    }
    return Execution.of(COMMITTED);
  }

  /** A refused lock is the harness's failure, never a rolled-back command. */
  private void lock(ExternalTaskHandle external) {
    try {
      engine.getExternalTaskService().lock(external.externalTaskId(), WORKER_ID, LOCK_DURATION_MS);
    } catch (ProcessEngineException refused) {
      throw new IllegalStateException("CIB refused to lock external task " + external.externalTaskId(), refused);
    }
  }

  private Long executeToCompletion(JobHandle job, int initialRetries, boolean first) {
    var management = engine.getManagementService();
    try {
      jobs.execute(job.jobId());
    } catch (RuntimeException failure) {
      // The continuation a delivered result reaches failed inside the job, which CIB retains with one retry fewer:
      // CIB-EXT-0026's reading, one failed run as a technical failure's, whose incident opens at zero.
      CibSevenEngineScenarioRunner.requireNoIntegrityViolation(failure);
      // Without the profile's incident creation the failing job's lifecycle is not CIB-EXT-0026's, so the scenario
      // must declare it rather than answer a rollback no cibseven profile selects.
      if (!incidentsEnabled) {
        throw new IllegalStateException("A delivered result's failing continuation needs the scenario's options.incidents", failure);
      }
      var failed = management.createJobQuery().jobId(job.jobId()).singleResult();
      if (!lowered(failed, initialRetries, first)) {
        throw failure;
      }
      requireIncidentAtZero(job.engineInstanceId(), job.jobId(), failed.getRetries());
      return (long) failed.getRetries();
    }
    if (management.createJobQuery().jobId(job.jobId()).count() != 0) {
      throw new IllegalStateException("CIB retained the Service Task job after its result");
    }
    return null;
  }

  /**
   * Runs a technical failure's one execution of the effect's job: CIB rolls the run back and lowers the job's retries
   * (`DefaultJobRetryCmd`), opening its failed-job incident at zero; the retries left, or null when a boundary whose
   * Error code names the failure's exception class caught it and completed the job.
   */
  private Long failOnce(JobHandle job, int before, boolean first) {
    var management = engine.getManagementService();
    try {
      jobs.execute(job.jobId());
    } catch (RuntimeException expected) {
      CibSevenEngineScenarioRunner.requireNoIntegrityViolation(expected);
      var failed = management.createJobQuery().jobId(job.jobId()).singleResult();
      if (!lowered(failed, before, first)) {
        throw new IllegalStateException("CIB did not decrement the failed public job", expected);
      }
      requireIncidentAtZero(job.engineInstanceId(), job.jobId(), failed.getRetries());
      return (long) failed.getRetries();
    }
    // A boundary whose Error code names the failure's exception class or a superclass catches it and completes the
    // job (`ErrorEventDefinition#catchesException`, `BpmnExceptionHandler#propagateExceptionAsError`): CIB's answer.
    if (management.createJobQuery().jobId(job.jobId()).count() != 0) {
      throw new IllegalStateException("A scripted technical failure neither failed nor completed the job");
    }
    return null;
  }

  /**
   * Whether a failed run lowered the job's retries exactly as CIB's `DefaultJobRetryCmd` does
   * (`DefaultJobRetryCmd.java:94-123`): by one, or, on the job's first failure (no exception recorded before it) under a
   * `camunda:failedJobRetryTimeCycle`, to the cycle's retries less one, read from CIB's parsed configuration of the job's
   * activity (`DefaultFailedJobParseListener.FAILED_JOB_CONFIGURATION`).
   */
  private boolean lowered(org.cibseven.bpm.engine.runtime.Job failed, int before, boolean first) {
    return failed != null && decremented(failed.getRetries(), before, first, cycleRetries(failed));
  }

  /** The retries a failed run leaves, as `DefaultJobRetryCmd` sets them, against the run's `retries`. */
  static boolean decremented(Integer retries, int before, boolean first, Integer cycleRetries) {
    return retries != null && retries == (first && cycleRetries != null ? cycleRetries : before) - 1;
  }

  /** The retries of the retry cycle CIB parsed for the job's activity, or null when it has none. */
  private Integer cycleRetries(org.cibseven.bpm.engine.runtime.Job job) {
    var configuration = ((ProcessEngineImpl) engine).getProcessEngineConfiguration().getCommandExecutorTxRequired()
        .execute(context -> {
          var definition = context.getProcessEngineConfiguration().getDeploymentCache()
              .findDeployedProcessDefinitionById(job.getProcessDefinitionId());
          var activity = definition.findActivity(((JobEntity) job).getActivityId());
          return activity == null ? null
              : activity.getProperties().get(DefaultFailedJobParseListener.FAILED_JOB_CONFIGURATION);
        });
    if (configuration == null) {
      return null;
    }
    if (configuration.getExpression() != null) {
      throw new IllegalStateException("A retry cycle expression has no count the runner can check");
    }
    return configuration.getRetries();
  }

  /** A failed job without retries left carries exactly one failed-job incident, and one with retries left none. */
  private void requireIncidentAtZero(String engineInstanceId, String jobId, int retries) {
    var incidents =
        engine.getRuntimeService().createIncidentQuery().processInstanceId(engineInstanceId).list().stream()
            .filter(incident -> jobId.equals(incident.getConfiguration()))
            .toList();
    if (incidents.size() != (retries == 0 ? 1 : 0)) {
      throw new IllegalStateException("CIB's failed-job incidents do not match the job's retries: " + List.copyOf(incidents));
    }
  }
}
