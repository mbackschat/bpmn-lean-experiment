package org.bpmnlean.cibseven;

import java.time.Duration;
import java.time.OffsetDateTime;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.Date;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.bpmnlean.cibseven.CibSevenIncidentProtocol.FailedJobIncident;
import org.bpmnlean.cibseven.CibSevenIncidentProtocol.IncidentJob;
import org.bpmnlean.cibseven.CibSevenOccurrences.Instance;
import org.bpmnlean.cibseven.CibStateQueryEvidence.AddresslessReceiveWait;
import org.bpmnlean.cibseven.CibStateQueryEvidence.MessageSubscription;
import org.bpmnlean.cibseven.CibStateQueryEvidence.ProcessVariableSnapshot;
import org.bpmnlean.cibseven.ScenarioDiagnosticsProtocol.EffectJob;
import org.bpmnlean.cibseven.ScenarioDiagnosticsProtocol.FormFieldEvidence;
import org.bpmnlean.cibseven.ScenarioDiagnosticsProtocol.IdentityLinkEvidence;
import org.bpmnlean.cibseven.ScenarioDiagnosticsProtocol.TaskQueryTask;
import org.bpmnlean.cibseven.ScenarioDiagnosticsProtocol.TimerJob;
import org.bpmnlean.cibseven.ScenarioProtocol.ConditionalDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.DirectMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.Effect;
import org.bpmnlean.cibseven.ScenarioProtocol.EffectDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.FormField;
import org.bpmnlean.cibseven.ScenarioProtocol.ActivationRole;
import org.bpmnlean.cibseven.ScenarioProtocol.IncidentDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.IncidentJobSubject;
import org.bpmnlean.cibseven.ScenarioProtocol.IncidentTimerSubject;
import org.bpmnlean.cibseven.ScenarioProtocol.JobDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.JobPhase;
import org.bpmnlean.cibseven.ScenarioProtocol.MessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.MessageDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.OccurrenceId;
import org.bpmnlean.cibseven.ScenarioProtocol.OpenWait;
import org.bpmnlean.cibseven.ScenarioProtocol.OperationMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.Recurrence;
import org.bpmnlean.cibseven.ScenarioProtocol.SignalDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.TimerDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.UnspecifiedMessageChannel;
import org.bpmnlean.cibseven.ScenarioProtocol.UserTaskDetail;
import org.bpmnlean.cibseven.ScenarioProtocol.VariableBinding;
import org.cibseven.bpm.engine.ProcessEngine;
import org.cibseven.bpm.engine.impl.bpmn.parser.BpmnParse;
import org.cibseven.bpm.engine.impl.jobexecutor.AsyncContinuationJobHandler;
import org.cibseven.bpm.engine.impl.jobexecutor.MessageJobDeclaration;
import org.cibseven.bpm.engine.impl.jobexecutor.ProcessEventJobHandler;
import org.cibseven.bpm.engine.impl.persistence.entity.JobEntity;
import org.cibseven.bpm.engine.impl.persistence.entity.TimerEntity;
import org.cibseven.bpm.engine.runtime.EventSubscription;
import org.cibseven.bpm.engine.runtime.Job;
import org.cibseven.bpm.engine.task.Task;
import org.cibseven.bpm.model.bpmn.BpmnModelInstance;
import org.cibseven.bpm.model.bpmn.instance.Activity;
import org.cibseven.bpm.model.bpmn.instance.BaseElement;
import org.cibseven.bpm.model.bpmn.instance.BoundaryEvent;
import org.cibseven.bpm.model.bpmn.instance.BusinessRuleTask;
import org.cibseven.bpm.model.bpmn.instance.CancelEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.CatchEvent;
import org.cibseven.bpm.model.bpmn.instance.CompensateEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.ComplexGateway;
import org.cibseven.bpm.model.bpmn.instance.ConditionalEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.EndEvent;
import org.cibseven.bpm.model.bpmn.instance.ErrorEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.EventBasedGateway;
import org.cibseven.bpm.model.bpmn.instance.Gateway;
import org.cibseven.bpm.model.bpmn.instance.IntermediateCatchEvent;
import org.cibseven.bpm.model.bpmn.instance.IntermediateThrowEvent;
import org.cibseven.bpm.model.bpmn.instance.LinkEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.Message;
import org.cibseven.bpm.model.bpmn.instance.MessageEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.MultiInstanceLoopCharacteristics;
import org.cibseven.bpm.model.bpmn.instance.Operation;
import org.cibseven.bpm.model.bpmn.instance.ReceiveTask;
import org.cibseven.bpm.model.bpmn.instance.ScriptTask;
import org.cibseven.bpm.model.bpmn.instance.SendTask;
import org.cibseven.bpm.model.bpmn.instance.SequenceFlow;
import org.cibseven.bpm.model.bpmn.instance.ServiceTask;
import org.cibseven.bpm.model.bpmn.instance.SignalEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.StartEvent;
import org.cibseven.bpm.model.bpmn.instance.SubProcess;
import org.cibseven.bpm.model.bpmn.instance.TerminateEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.ThrowEvent;
import org.cibseven.bpm.model.bpmn.instance.TimerEventDefinition;
import org.cibseven.bpm.model.bpmn.instance.UserTask;
import org.cibseven.bpm.model.bpmn.instance.cibseven.CamundaInputOutput;
import org.cibseven.bpm.model.bpmn.instance.cibseven.CamundaInputParameter;

/**
 * The one projection from CIB engine state to the canonical `openWaits`, for the running root instance and every
 * called instance below it: User Tasks, Message, Signal and conditional event subscriptions, addressless Receive
 * Tasks, timer jobs, asynchronous Service Task jobs and their failed-job incidents, and external tasks.
 *
 * <p>Each wait keeps the engine handle a command needs to act on it, so command execution resolves a stimulus's
 * occurrence against the same projection the trace publishes. Detail fields CIB does not expose are written from the
 * model where it declares them, else at the kernel's default; the report of this re-cut lists them.
 */
final class CibSevenOpenWaitProjector {

  private static final Comparator<OccurrenceId> OCCURRENCE_ORDER =
      Comparator.comparing(OccurrenceId::processInstanceId, WireStrings::compare)
          .thenComparing(OccurrenceId::elementId, WireStrings::compare)
          .thenComparingLong(OccurrenceId::activation)
          .thenComparingInt(id -> id.role() == null ? -1 : id.role().ordinal());

  /** The canonical wait order of `canonical-result.schema.json`. */
  static final Comparator<ProjectedWait> WAIT_ORDER =
      Comparator.comparing((ProjectedWait wait) -> wait.openWait().id(), OCCURRENCE_ORDER)
          .thenComparing(wait -> wait.openWait().detail().kindName(), WireStrings::compare);

  // CIB answers the task, identity-link, subscription, job and incident queries without an ORDER BY, so H2 returns
  // rows in the string order of their identifiers. The runner's per-scenario counter issues those identifiers, so the
  // order shifts whenever an unrelated change moves the counter across a digit boundary (#111): every set-valued list
  // the projection records takes one canonical order instead, over all its fields where no key identifies an entry.
  private static final Comparator<String> NULLABLE_WIRE_ORDER = Comparator.nullsFirst(WireStrings::compare);

  private static final Comparator<IdentityLinkEvidence> IDENTITY_LINK_ORDER =
      Comparator.comparing(IdentityLinkEvidence::type, WireStrings::compare)
          .thenComparing(IdentityLinkEvidence::userId, NULLABLE_WIRE_ORDER)
          .thenComparing(IdentityLinkEvidence::groupId, NULLABLE_WIRE_ORDER);

  private static final Comparator<MessageSubscription> SUBSCRIPTION_ORDER =
      Comparator.comparing(MessageSubscription::elementId, WireStrings::compare)
          .thenComparing(MessageSubscription::eventName, NULLABLE_WIRE_ORDER)
          .thenComparing(MessageSubscription::messageId, WireStrings::compare)
          .thenComparing(MessageSubscription::processInstanceIdMatches)
          .thenComparing(MessageSubscription::executionIdPresent);

  private static final Comparator<TimerJob> TIMER_ORDER =
      Comparator.comparing(TimerJob::elementId, WireStrings::compare)
          .thenComparingLong(TimerJob::dueDateDeltaMs)
          .thenComparing(TimerJob::executable);

  /** An effect's activation numbers it within its element and instance; the instance order breaks the last tie. */
  private static final Comparator<EffectJob> EFFECT_ORDER =
      Comparator.comparing(EffectJob::elementId, WireStrings::compare).thenComparingLong(EffectJob::activation);

  private static final Comparator<IncidentJob> INCIDENT_ORDER =
      Comparator.comparing(IncidentJob::elementId, WireStrings::compare)
          .thenComparing(IncidentJob::publicJobId, WireStrings::compare);

  private final ProcessEngine engine;
  private final Date logicalEpoch;
  private final boolean incidentsCancellable;
  private final CibSevenEffectBindings effectBindings;
  /** Every failed-job incident seen per job within the scenario: the effect's `failures` count. */
  private final Map<String, Set<String>> incidentsByJob = new HashMap<>();

  CibSevenOpenWaitProjector(
      ProcessEngine engine,
      Date logicalEpoch,
      boolean incidentsCancellable,
      CibSevenEffectBindings effectBindings) {
    this.engine = engine;
    this.logicalEpoch = logicalEpoch;
    this.incidentsCancellable = incidentsCancellable;
    this.effectBindings = effectBindings;
  }

  /** What a command acts on: one engine object per wait. */
  sealed interface Handle {}

  record TaskHandle(String taskId) implements Handle {}

  record SubscriptionHandle(String eventName, String executionId, String subscriptionId) implements Handle {}

  record AddresslessHandle(String executionId) implements Handle {}

  record JobHandle(String jobId, String engineInstanceId, String elementId) implements Handle {}

  record ExternalTaskHandle(String externalTaskId) implements Handle {}

  record ProjectedWait(OpenWait openWait, Handle handle) {}

  record Projection(
      List<ProjectedWait> waits,
      List<TaskQueryTask> tasks,
      List<MessageSubscription> subscriptions,
      List<AddresslessReceiveWait> addressless,
      List<TimerJob> timers,
      List<EffectJob> effects,
      List<IncidentJob> incidents) {}

  Projection project(List<Instance> instances, CibSevenOccurrences occurrences) {
    var projection =
        new Projection(
            new ArrayList<>(), new ArrayList<>(), new ArrayList<>(), new ArrayList<>(), new ArrayList<>(),
            new ArrayList<>(), new ArrayList<>());
    // Called instances arrive in the engine's query order; their stable identifiers order them, and the stable sorts
    // below keep that order among entries of different instances that compare equal.
    var ordered = instances.stream().sorted(Comparator.comparing(Instance::stableId, WireStrings::compare)).toList();
    for (var instance : ordered) {
      projectTasks(instance, occurrences, projection);
      projectSubscriptions(instance, occurrences, projection);
      projectAddressless(instance, occurrences, projection);
      projectJobs(instance, occurrences, projection);
      projectExternalTasks(instance, occurrences, projection);
    }
    projection.waits().sort(WAIT_ORDER);
    projection.subscriptions().sort(SUBSCRIPTION_ORDER);
    projection.timers().sort(TIMER_ORDER);
    projection.effects().sort(EFFECT_ORDER);
    projection.incidents().sort(INCIDENT_ORDER);
    return projection;
  }

  private void projectTasks(Instance instance, CibSevenOccurrences occurrences, Projection projection) {
    var taskService = engine.getTaskService();
    var tasks =
        new ArrayList<Task>(
            taskService.createTaskQuery().processInstanceId(instance.engineId()).initializeFormKeys().list());
    var activations = new HashMap<String, Long>();
    for (var task : tasks) {
      activations.put(
          task.getId(), occurrences.activation(instance, task.getTaskDefinitionKey(), task.getExecutionId()));
    }
    tasks.sort(
        Comparator.comparing(Task::getTaskDefinitionKey, WireStrings::compare)
            .thenComparingLong(task -> activations.get(task.getId())));
    for (var task : tasks) {
      var links =
          taskService.getIdentityLinksForTask(task.getId()).stream()
              .map(link -> new IdentityLinkEvidence(link.getType(), link.getUserId(), link.getGroupId()))
              .sorted(IDENTITY_LINK_ORDER)
              .toList();
      var fields =
          engine.getFormService().getTaskFormData(task.getId()).getFormFields().stream()
              .map(field -> new FormFieldEvidence(field.getId(), field.getTypeName()))
              .toList();
      projection.tasks().add(
          links.isEmpty() && fields.isEmpty()
              ? new TaskQueryTask(task.getTaskDefinitionKey(), task.getName())
              : new TaskQueryTask(task.getTaskDefinitionKey(), task.getName(), links, fields));
      long activation = activations.get(task.getId());
      var detail = userTaskDetail(instance.model(), task, links, fields);
      projection.waits().add(
          wait(instance, task.getTaskDefinitionKey(), activation, detail, new TaskHandle(task.getId())));
    }
  }

  private UserTaskDetail userTaskDetail(
      BpmnModelInstance model,
      Task task,
      List<IdentityLinkEvidence> links,
      List<FormFieldEvidence> fields) {
    var declared = (UserTask) model.getModelElementById(task.getTaskDefinitionKey());
    var candidates = links.stream().filter(link -> "candidate".equals(link.type())).toList();
    return new UserTaskDetail(
        task.getName(),
        task.getDescription(),
        task.getAssignee(),
        // CIB lists candidate identity links in no stable order (two runs of one scenario in one engine differ), and
        // the canonical result compares candidates as multisets, so the projection fixes one order for its evidence.
        candidates.stream().map(IdentityLinkEvidence::userId).filter(id -> id != null)
            .sorted(WireStrings::compare).toList(),
        candidates.stream().map(IdentityLinkEvidence::groupId).filter(id -> id != null)
            .sorted(WireStrings::compare).toList(),
        task.getFormKey(),
        fields.stream().map(field -> new FormField(field.id(), field.typeName())).toList(),
        instant(task.getDueDate()),
        instant(task.getFollowUpDate()),
        // CIB gives every task a priority; the kernel publishes one only where the model declares it.
        // Published as its decimal text: a Java int may be negative, which a wire number is only as an Integer value.
        declared.getCamundaPriority() == null ? null : Integer.toString(task.getPriority()),
        inputs(declared, task.getExecutionId()));
  }

  /** The task's declared input parameters, read from its execution's local variables. */
  private List<VariableBinding> inputs(Activity declared, String executionId) {
    var names = new LinkedHashSet<String>();
    var extensions = declared.getExtensionElements();
    if (extensions != null) {
      for (var io : extensions.getElementsQuery().filterByType(CamundaInputOutput.class).list()) {
        io.getCamundaInputParameters().stream().map(CamundaInputParameter::getCamundaName).forEach(names::add);
      }
    }
    var locals = engine.getRuntimeService().getVariablesLocal(executionId);
    return names.stream()
        .filter(locals::containsKey)
        .map(name -> ScenarioVariableValueProjection.project(new ProcessVariableSnapshot(name, locals.get(name))))
        .sorted(Comparator.comparing(VariableBinding::name, WireStrings::compare))
        .toList();
  }

  private void projectSubscriptions(Instance instance, CibSevenOccurrences occurrences, Projection projection) {
    var subscriptions =
        engine.getRuntimeService().createEventSubscriptionQuery().processInstanceId(instance.engineId()).list();
    for (var subscription : subscriptions) {
      var elementId = subscription.getActivityId();
      var handle =
          new SubscriptionHandle(
              subscription.getEventName(), subscription.getExecutionId(), subscription.getId());
      var detail =
          switch (subscription.getEventType()) {
            case "message" -> messageDetail(instance, subscription, projection);
            case "signal" -> new SignalDetail(subscription.getEventName(), false);
            case "conditional" -> conditionalDetail(instance.model(), elementId);
            // A compensation subscription is retention, not a wait.
            case "compensate" -> null;
            default -> throw new IllegalStateException(
                "Unsupported CIB event subscription type " + subscription.getEventType());
          };
      if (detail != null) {
        var activation =
            occurrences.subscriptionActivation(
                instance, elementId, subscription.getExecutionId(), subscription.getId());
        projection.waits().add(wait(instance, elementId, activation, detail, handle));
      }
    }
  }

  private MessageDetail messageDetail(Instance instance, EventSubscription subscription, Projection projection) {
    var element = instance.model().getModelElementById(subscription.getActivityId());
    var channel = channel(element);
    var messageId =
        switch (channel) {
          case DirectMessageChannel direct -> direct.messageId();
          case OperationMessageChannel operation -> operation.messageId();
          case UnspecifiedMessageChannel ignored ->
              throw new IllegalStateException("CIB Message subscription without a Message");
        };
    projection.subscriptions().add(
        new MessageSubscription(
            subscription.getActivityId(),
            subscription.getEventName(),
            messageId,
            instance.engineId().equals(subscription.getProcessInstanceId()),
            subscription.getExecutionId() != null));
    return new MessageDetail(channel, writesPayload(element), List.of());
  }

  /** Whether the catching element writes the delivered payload: it declares a data output association. */
  private static boolean writesPayload(Object element) {
    return switch (element) {
      case CatchEvent event -> !event.getDataOutputAssociations().isEmpty();
      case Activity activity -> !activity.getDataOutputAssociations().isEmpty();
      default -> false;
    };
  }

  private static MessageChannel channel(Object element) {
    Message message = null;
    Operation operation = null;
    if (element instanceof ReceiveTask receive) {
      message = receive.getMessage();
      operation = receive.getOperation();
    } else if (element instanceof CatchEvent event) {
      for (var definition : event.getEventDefinitions()) {
        if (definition instanceof MessageEventDefinition messageDefinition) {
          message = messageDefinition.getMessage();
          operation = messageDefinition.getOperation();
        }
      }
    }
    if (operation != null) {
      var carried = message != null ? message : operation.getInMessage();
      return new OperationMessageChannel(
          ((BaseElement) operation.getParentElement()).getId(), operation.getId(), carried.getId());
    }
    return message == null ? new UnspecifiedMessageChannel() : new DirectMessageChannel(message.getId());
  }

  private static ConditionalDetail conditionalDetail(BpmnModelInstance model, String elementId) {
    var element = model.getModelElementById(elementId);
    if (element instanceof CatchEvent event) {
      for (var definition : event.getEventDefinitions()) {
        if (definition instanceof ConditionalEventDefinition conditional) {
          return new ConditionalDetail(
              conditional.getCamundaVariableName(), conditional.getCamundaVariableEventsList(), null);
        }
      }
    }
    throw new IllegalStateException("Conditional subscription " + elementId + " has no conditional definition");
  }

  /**
   * A Receive Task without a Message keeps no event subscription in CIB Seven `2.2.0` (`CIB-OP-0011`): its wait is
   * each activity instance of such a task.
   */
  private void projectAddressless(Instance instance, CibSevenOccurrences occurrences, Projection projection) {
    for (var receive : instance.model().getModelElementsByType(ReceiveTask.class)) {
      if (receive.getMessage() != null || receive.getOperation() != null) {
        continue;
      }
      for (var node : CibSevenOccurrences.activityInstances(instance.tree(), receive.getId())) {
        var executionId = node.getExecutionIds()[0];
        projection.addressless().add(new AddresslessReceiveWait(receive.getId()));
        projection.waits().add(
            wait(
                instance,
                receive.getId(),
                occurrences.ordinal(instance.engineId(), receive.getId(), node.getId()),
                new MessageDetail(new UnspecifiedMessageChannel(), false, List.of()),
                new AddresslessHandle(executionId)));
      }
    }
  }

  /**
   * An external task waits without a job, and the kernel stands it as an effect under its topic's descriptor
   * (CIB-EXT-0061). It begins with its activity instance, and its arguments are not projected, as no effect's are.
   * The runner reports no worker failure, so the occurrence has no incident to count.
   */
  private void projectExternalTasks(Instance instance, CibSevenOccurrences occurrences, Projection projection) {
    var tasks = engine.getExternalTaskService().createExternalTaskQuery().processInstanceId(instance.engineId()).list();
    for (var task : tasks) {
      var activation = occurrences.activation(instance, task.getActivityId(), task.getExecutionId());
      var effect =
          new Effect(CibSevenScriptedEffect.EXTERNAL_TASK_PROTOCOL, task.getTopicName(), List.of(), 0, null);
      projection.waits().add(
          wait(
              instance, task.getActivityId(), activation, new EffectDetail(effect),
              new ExternalTaskHandle(task.getId())));
    }
  }

  private void projectJobs(Instance instance, CibSevenOccurrences occurrences, Projection projection) {
    var management = engine.getManagementService();
    for (var job : management.createJobQuery().processInstanceId(instance.engineId()).list()) {
      if (deliversSignal(job)) {
        var catching = occurrences.deliveringElement(job);
        projectJob(
            instance, projection, job, catching, occurrences.deliveryActivation(instance, catching, job),
            ActivationRole.JOB, JobPhase.DELIVERY, null,
            management.createJobQuery().jobId(job.getId()).executable().count() == 1,
            new JobHandle(job.getId(), instance.engineId(), catching));
        continue;
      }
      var definition =
          management.createJobDefinitionQuery().jobDefinitionId(job.getJobDefinitionId()).singleResult();
      if (definition == null) {
        throw new IllegalStateException("Job has no public JobDefinition " + job.getJobDefinitionId());
      }
      var elementId = definition.getActivityId();
      var executable = management.createJobQuery().jobId(job.getId()).executable().count() == 1;
      var handle = new JobHandle(job.getId(), instance.engineId(), elementId);
      var effect = effectTask(instance, elementId, definition.getJobConfiguration());
      if (job instanceof TimerEntity timer) {
        projectTimer(instance, occurrences, projection, timer, elementId, executable, handle);
      } else if (effect != null) {
        projectEffect(instance, occurrences, projection, job, effect, executable, handle);
      } else {
        switch (continuation(instance.model(), elementId, definition.getJobConfiguration())) {
          case JOB -> projectContinuation(
              instance, occurrences, projection, job, definition.getJobConfiguration(), elementId, executable, handle);
          case INSTANCE -> projectJob(
              instance, projection, job, elementId, occurrences.pendingActivation(instance, elementId, job), null,
              JobPhase.INSTANCE, null, executable, handle);
          case INSTANCE_AFTER -> projectJob(
              instance, projection, job, elementId, occurrences.jobActivation(instance, elementId, job),
              ActivationRole.JOB, JobPhase.INSTANCE_AFTER, null, executable, handle);
          case CROSSED -> {
            // A crossed mark's job whose release failed stands as CIB keeps it (CIB-EXT-0026): its job wait, or its
            // incident once its retries are spent, where the kernel failed the effect on its own wait (CIB-EXT-0049).
            // `crossedJobs` releases no such job again.
            if (job.getExceptionMessage() == null) {
              throw new IllegalStateException("Unreleased asynchronous continuation at " + elementId
                  + ": the kernel crosses the mark inside the input, whose command releases CIB's job (CIB-LIM-0139)");
            }
            projectContinuation(
                instance, occurrences, projection, job, definition.getJobConfiguration(), elementId, executable, handle);
          }
          case UNREAD -> throw new IllegalStateException("Unsupported asynchronous continuation at " + elementId);
        }
      }
    }
  }

  /**
   * Whether CIB scheduled the job to hand an asynchronously thrown Signal to its catch (CIB-EXT-0073). It belongs to the
   * receiving instance (`EventSubscriptionJobDeclaration.java`, `newJobInstance`) and has no job definition, since its
   * declaration stands only at its activity (`BpmnParse.java:1329-1342`).
   */
  private static boolean deliversSignal(Job job) {
    return ProcessEventJobHandler.TYPE.equals(((JobEntity) job).getJobHandlerType());
  }

  /**
   * The jobs of marks the kernel crosses inside the input (`Continuation.CROSSED`, CIB-LIM-0139), in the order CIB
   * created them: read as `projectJobs` reads a job, so a job is released exactly where its projection would refuse it.
   * A job whose run failed is none of them: it records the failure's message, which CIB clears only by a successful run,
   * and stands as the job wait `projectJobs` publishes for it, which a scenario's stimulus runs. The runner's identifiers
   * count up (`CibSevenEngineBundleFactory.ScenarioIds`), so their numeric order is creation
   * order.
   */
  List<String> crossedJobs(List<Instance> instances) {
    var management = engine.getManagementService();
    var crossed = new ArrayList<String>();
    for (var instance : instances) {
      for (var job : management.createJobQuery().processInstanceId(instance.engineId()).list()) {
        if (deliversSignal(job)) {
          continue;
        }
        var definition =
            management.createJobDefinitionQuery().jobDefinitionId(job.getJobDefinitionId()).singleResult();
        if (definition == null) {
          throw new IllegalStateException("Job has no public JobDefinition " + job.getJobDefinitionId());
        }
        var elementId = definition.getActivityId();
        var configuration = definition.getJobConfiguration();
        if (!(job instanceof TimerEntity)
            && job.getExceptionMessage() == null
            && effectTask(instance, elementId, configuration) == null
            && continuation(instance.model(), elementId, configuration) == Continuation.CROSSED) {
          crossed.add(job.getId());
        }
      }
    }
    crossed.sort(Comparator.comparingLong(Long::parseLong));
    return crossed;
  }

  /** The delegated task an `asyncBefore` Service or Send Task job stands for, the kernel's effect; null otherwise. */
  private static DelegatedTask effectTask(Instance instance, String elementId, String configuration) {
    if (!MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)) {
      return null;
    }
    return switch (instance.model().getModelElementById(elementId)) {
      case ServiceTask task -> new DelegatedTask(
          task.getId(), task.getImplementation(), task.getAttributeValue("implementation"),
          task.getCamundaDelegateExpression());
      case SendTask task -> new DelegatedTask(
          task.getId(), task.getImplementation(), task.getAttributeValue("implementation"),
          task.getCamundaDelegateExpression());
      case null, default -> null;
    };
  }

  /**
   * A Timer job: the kernel's Timer wait, and once a failed firing spent its retries, an incident with the Timer as
   * subject (`TimerDetail.incidentOpen`): CIB runs a Timer in a job (`TimerEntity` is a `JobEntity`), whose failed-job
   * incident opens at zero retries (`JobEntity.java:312-330`). A Timer job that failed enters the incident evidence.
   */
  private void projectTimer(
      Instance instance,
      CibSevenOccurrences occurrences,
      Projection projection,
      TimerEntity timer,
      String elementId,
      boolean executable,
      JobHandle handle) {
    var deadlineMs = timer.getDuedate().getTime() - logicalEpoch.getTime();
    projection.timers().add(new TimerJob(elementId, deadlineMs, executable));
    var activation = occurrences.subscriptionActivation(instance, elementId, timer.getExecutionId(), timer.getId());
    var recurrence =
        remaining(recurrence(timer.getRepeat()), occurrences.chainFirings(instance.engineId(), timer.getId()));
    var incidents =
        engine.getRuntimeService().createIncidentQuery().processInstanceId(instance.engineId()).list().stream()
            .filter(incident -> timer.getId().equals(incident.getConfiguration()))
            .toList();
    if (incidents.size() > 1) {
      throw new IllegalStateException("Job " + timer.getId() + " has more than one incident");
    }
    var seen = incidentsByJob.computeIfAbsent(timer.getId(), ignored -> new LinkedHashSet<>());
    incidents.forEach(incident -> seen.add(incident.getId()));
    FailedJobIncident raw = null;
    if (incidents.isEmpty()) {
      projection.waits().add(wait(instance, elementId, activation, new TimerDetail(deadlineMs, recurrence), handle));
    } else {
      var incident = incidents.getFirst();
      raw =
          new FailedJobIncident(
              incident.getId(), incident.getIncidentType(), incident.getConfiguration(),
              incident.getProcessInstanceId(), incident.getActivityId(), incident.getCauseIncidentId(),
              incident.getRootCauseIncidentId());
      projection.waits().add(
          wait(
              instance, elementId, activation,
              new IncidentDetail(
                  new IncidentTimerSubject(deadlineMs, recurrence), seen.size(), incidentsCancellable),
              handle));
    }
    // Only a failed Timer job enters the incident evidence, so a scenario whose Timers never fail keeps its evidence.
    if (timer.getExceptionMessage() != null || raw != null) {
      projection.incidents().add(
          new IncidentJob(
              timer.getId(), timer.getRetries(), executable, true, timer.getProcessInstanceId(), elementId, raw));
    }
  }

  /** How the kernel reads a CIB continuation job that stands no effect. */
  private enum Continuation {
    /** The kernel's job wait (`Element.jobBefore`, `Element.jobAfter`). */
    JOB,
    /**
     * A Multi-Instance instance's `asyncBefore` job, which the kernel stages on the instance's own identity
     * (`Program.stagesInstances`, R-01, CIB-OP-0008).
     */
    INSTANCE,
    /**
     * A Multi-Instance instance's `asyncAfter` job at the inner activity, which the kernel stands on an anchor on the
     * element's job counter in the instance's scope occurrence, whose run counts the instance (R-04).
     */
    INSTANCE_AFTER,
    /** A mark the kernel crosses inside the input (CIB-EXT-0027). */
    CROSSED,
    /**
     * A mark on work this runner does not read: a Script Task's `asyncBefore`, whose job the kernel stands as an effect,
     * and a Business Rule Task's that delegates instead of naming a decision, which the kernel reads as Service work.
     */
    UNREAD
  }

  /**
   * Whether the kernel stands the mark as a job of its own (`Element.jobBefore`, `Element.jobAfter`,
   * `packages/kernel/src/il/types.ts`): an `asyncBefore` an arrival by a flow meets, or an `asyncAfter` on an element
   * other than a compensation handler (`Feature.Flow.leaveBy`), its job per flow or, with no outgoing flow, its
   * `finish` job, CIB's deferred `ACTIVITY_END`, on an Activity or a Sub-Process other than an Event Sub-Process, neither
   * with a loop; and the `asyncBefore` of a looping one's Multi-Instance body (CIB's activity `<id>#multiInstanceBody`,
   * `BpmnParse.java:185`) an arrival by a flow meets, whatever its work (`Element.bodyStanding`), and the body's
   * `asyncAfter`, its jobs on the flows the body leaves by (R-02); and the Event, boundary and Gateway marks
   * `eventContinuation`, `boundaryContinuation` and `gatewayContinuation` read as jobs (R-08, R-09, R-36); and an
   * instance's `asyncBefore` CIB stands at the inner activity `<id>` (`BpmnParse.java:2412-2426`), which the kernel
   * stages on the instance's own identity (`INSTANCE`, {@link CibSevenOccurrences#stagesInstances}); and an instance's
   * `asyncAfter` CIB stands at the inner activity, which the kernel stands on the element's job counter (`INSTANCE_AFTER`,
   * R-04); and a Compensation Event Sub-Process's `asyncBefore`, which CIB stands on the compensating execution before it
   * creates the Event Sub-Process's scope (`CompensationEventHandler.java:70-71`,
   * `PvmAtomicOperationActivityStartCreateScope.java:30`) and the kernel in the handler's context
   * (`elementStandsHandler`, R-07); and the `asyncBefore` of an Event Sub-Process a Message, Signal, Conditional or
   * Timer starts, whose job CIB makes of the Event Sub-Process's create-scope step in the scope its
   * start fires in (`PvmAtomicOperationInterruptScope.java:42`, `PvmAtomicOperationCreateConcurrentExecution.java:58-69`)
   * and the kernel stands there (`elementStandsParent`, R-06); and the `asyncBefore` of the start Event of the instance a scenario starts, which the
   * kernel stands in place of the start's begin (`programStandingStart`, R-37) and whose job CIB makes of the process
   * start (`PvmAtomicOperationProcessStart.java:33-35`), a called instance's alike (`programStartStands`, which admission
   * still refuses, `job.asynchronous.calledStart`); and the `asyncBefore` of a Sub-Process's or Event Sub-Process's start
   * Event, which the kernel stands inside the scope occurrence the Scope's begin entered (`programStandingScopeStart`,
   * R-37) and CIB once the Scope's execution exists (`PvmExecutionImpl.java:632-648`); and a start Event's `asyncAfter`,
   * its jobs on the flows it leaves by as an Activity's (`elementJobAfter`, which admission still refuses,
   * `job.asynchronous.start`). Every other mark is one the kernel crosses: an effect host's instance mark, an Event
   * Sub-Process's other marks, an element begun without a flow (an implicit start or a compensation handler), and the
   * positions those name. Under the CIB profiles admission refuses each of them but an effect
   * host's instance mark, whose job stands as the effect (`Laws.AdmissionRegistry.effectHostMarked_of_admit`,
   * CIB-LIM-0139).
   */
  private static Continuation continuation(
      BpmnModelInstance model, String elementId, String configuration) {
    var element = model.getModelElementById(elementId);
    if (element instanceof StartEvent) {
      return Continuation.JOB;
    }
    if (element instanceof IntermediateCatchEvent || element instanceof IntermediateThrowEvent
        || element instanceof EndEvent) {
      return eventContinuation(model, (BaseElement) element, configuration);
    }
    if (element instanceof BoundaryEvent boundary) {
      return boundaryContinuation(boundary, configuration);
    }
    if (element instanceof Gateway gateway) {
      return gatewayContinuation(model, gateway, configuration);
    }
    if (elementId.endsWith(BpmnParse.MULTI_INSTANCE_BODY_ID_SUFFIX)) {
      var looping = elementId.substring(0, elementId.length() - BpmnParse.MULTI_INSTANCE_BODY_ID_SUFFIX.length());
      if (!(model.getModelElementById(looping) instanceof Activity activity)
          || (activity instanceof SubProcess subProcess && subProcess.triggeredByEvent())
          || activity.isForCompensation()) {
        return Continuation.CROSSED;
      }
      // The body's `asyncAfter` stands its jobs whatever its outflow (R-02); admission refuses the body with none
      // (`job.asynchronous.noOutflowScope`), since CIB keeps the body's scope until its `activity-end` job runs.
      if (MessageJobDeclaration.ASYNC_AFTER.equals(configuration)) {
        return Continuation.JOB;
      }
      return MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)
          && model.getModelElementsByType(SequenceFlow.class).stream().anyMatch(flow -> flow.getTarget() == activity)
          ? Continuation.JOB
          : Continuation.CROSSED;
    }
    if (MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)
        && CibSevenOccurrences.stagesInstances(model, elementId)) {
      return Continuation.INSTANCE;
    }
    if (MessageJobDeclaration.ASYNC_AFTER.equals(configuration)
        && model.getModelElementById(elementId) instanceof Activity inner
        && inner.getLoopCharacteristics() instanceof MultiInstanceLoopCharacteristics
        && !inner.isForCompensation()
        && !(inner instanceof SubProcess subProcess && subProcess.triggeredByEvent())) {
      return Continuation.INSTANCE_AFTER;
    }
    if (MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)
        && model.getModelElementById(elementId) instanceof SubProcess handler
        && handler.triggeredByEvent()
        && handler.getChildElementsByType(StartEvent.class).stream().anyMatch(start ->
            start.getEventDefinitions().stream().anyMatch(CompensateEventDefinition.class::isInstance))) {
      return Continuation.JOB;
    }
    if (MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)
        && model.getModelElementById(elementId) instanceof SubProcess fired
        && fired.triggeredByEvent()
        && fired.getChildElementsByType(StartEvent.class).stream().anyMatch(start ->
            start.getEventDefinitions().stream().anyMatch(definition ->
                definition instanceof MessageEventDefinition || definition instanceof SignalEventDefinition
                    || definition instanceof ConditionalEventDefinition
                    || definition instanceof TimerEventDefinition))) {
      return Continuation.JOB;
    }
    if (!(model.getModelElementById(elementId) instanceof Activity activity)
        || activity.getLoopCharacteristics() != null
        || (activity instanceof SubProcess subProcess && subProcess.triggeredByEvent())) {
      return Continuation.CROSSED;
    }
    // `FlowNode#getOutgoing` reads the optional `outgoing` child elements, which a model need not declare, so the flows
    // are found by their `sourceRef` and `targetRef`.
    var flows = model.getModelElementsByType(SequenceFlow.class);
    if (MessageJobDeclaration.ASYNC_AFTER.equals(configuration)) {
      return activity.isForCompensation() ? Continuation.CROSSED : Continuation.JOB;
    }
    if (flows.stream().noneMatch(flow -> flow.getTarget() == activity) || activity.isForCompensation()) {
      return Continuation.CROSSED;
    }
    // A Business Rule Task naming a decision evaluates it in the job's run, which the kernel stands as a job of its own
    // (`Work.standsAsJob`); one without a decision delegates as a Service Task does (`BpmnParse.java:2321-2324`).
    return activity instanceof ScriptTask
        || activity instanceof BusinessRuleTask rule && rule.getCamundaDecisionRef() == null
        ? Continuation.UNREAD
        : Continuation.JOB;
  }

  /**
   * Whether the kernel stands an intermediate or End Event's mark as a job on the Event's own job counter (R-08, R-09:
   * `Element.jobBefore`, `Element.jobAfter`), as CIB creates it at the operations it creates an Activity's at: every
   * mark but at the positions admission refuses under every profile (`Admission.Work.deferredPosition`,
   * `throw.message.asynchronous`), which stay crossed. They are a Link's, never parsed on a throw
   * (`BpmnParse.java:1616-1628`); an Error, Terminate or Cancel End's; a Message throw's or End's, which CIB runs as a
   * Service Task's when it names an implementation (`:1644-1653`, `:3175-3184`); an Event-Based Gateway target's
   * `asyncBefore`, whose job CIB stands without a flow at the firing; an `asyncBefore` no flow arrives at; and an
   * `asyncAfter` on an Event CIB parses as a scope (a catch no Event-Based Gateway arms, `:1531`; a Compensation throw
   * or End, `:1642`, `:3200`; an Event with `camunda:inputOutput`, `:4814`) with no outgoing flow, or with several
   * (`job.asynchronous.scopeOutflows`): the kernel numbers the jobs of a leave resumed from outside the command last flow
   * first, as CIB does (CIB-EXT-0027, `Feature.Flow.leaveBy`), but no witness observes the refused forms, and the scope
   * premise is not CIB's criterion. An `asyncAfter` with no outgoing flow elsewhere stands the `finish` job
   * (`activity-end`).
   */
  private static Continuation eventContinuation(BpmnModelInstance model, BaseElement event, String configuration) {
    var definitions = event instanceof CatchEvent caught
        ? caught.getEventDefinitions()
        : ((ThrowEvent) event).getEventDefinitions();
    var refused = definitions.stream().anyMatch(definition -> definition instanceof LinkEventDefinition
        || definition instanceof MessageEventDefinition && event instanceof ThrowEvent
        || event instanceof EndEvent && (definition instanceof ErrorEventDefinition
            || definition instanceof TerminateEventDefinition || definition instanceof CancelEventDefinition));
    if (refused) {
      return Continuation.CROSSED;
    }
    // `FlowNode#getOutgoing` reads the optional `outgoing` child elements, which a model need not declare, so the flows
    // are found by their `sourceRef` and `targetRef`.
    var flows = model.getModelElementsByType(SequenceFlow.class);
    var armed = flows.stream()
        .anyMatch(flow -> flow.getTarget() == event && flow.getSource() instanceof EventBasedGateway);
    if (MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)) {
      return armed || flows.stream().noneMatch(flow -> flow.getTarget() == event)
          ? Continuation.CROSSED
          : Continuation.JOB;
    }
    var extensions = event.getExtensionElements();
    var scope = event instanceof IntermediateCatchEvent && !armed
        || definitions.stream().anyMatch(definition -> definition instanceof CompensateEventDefinition)
        || extensions != null
            && !extensions.getElementsQuery().filterByType(CamundaInputOutput.class).list().isEmpty();
    var outgoing = flows.stream().filter(flow -> flow.getSource() == event).count();
    return scope && outgoing != 1 ? Continuation.CROSSED : Continuation.JOB;
  }

  /**
   * A boundary's marks as jobs on the boundary's own job counter: its `asyncAfter` one per flow the boundary leaves by
   * or, with none, its `finish` job (R-36, `Feature.Flow.leavesByJobs`), as CIB creates an Activity's, no boundary being
   * a scope (`BpmnParse.java:3280-3302`), so the jobs number in the flows' order; its `asyncBefore` the job CIB stands in
   * the firing command, after the interrupting cancel or the non-interrupting fork, with no flow (R-37,
   * `PvmAtomicOperationActivityStartCreateScope.java:28-30`). Releasing that job inside the input hid it while leaving
   * its rank on the counter (Verify run 48853988209). A compensation boundary's marks stay crossed
   * (`job.asynchronous.compensationBoundary`), as CIB takes no flow from it.
   */
  private static Continuation boundaryContinuation(BoundaryEvent boundary, String configuration) {
    return boundary.getEventDefinitions().stream().anyMatch(CompensateEventDefinition.class::isInstance)
        ? Continuation.CROSSED
        : Continuation.JOB;
  }

  /**
   * A Gateway's marks as the kernel's jobs on the Gateway's own job counter (R-36): its `asyncBefore` one per arrival by
   * a flow, a join's arrival included, and its `asyncAfter` one per flow it takes, in the flows' order, as CIB keeps no
   * Gateway but the Event-Based one as a scope (`BpmnParse.java:2099`). An `asyncBefore` no flow arrives at stays crossed
   * (`job.asynchronous.implicitStart`); an Event-Based Gateway's `asyncAfter` is CIB's deployment error
   * (`:2103-2105`), and a Complex Gateway, which CIB ignores (`:1416-1417`), is outside the kernel's Gateway kinds.
   */
  private static Continuation gatewayContinuation(BpmnModelInstance model, Gateway gateway, String configuration) {
    if (gateway instanceof ComplexGateway) {
      return Continuation.CROSSED;
    }
    var flows = model.getModelElementsByType(SequenceFlow.class);
    if (MessageJobDeclaration.ASYNC_BEFORE.equals(configuration)) {
      return flows.stream().noneMatch(flow -> flow.getTarget() == gateway) ? Continuation.CROSSED : Continuation.JOB;
    }
    return gateway instanceof EventBasedGateway ? Continuation.CROSSED : Continuation.JOB;
  }

  /**
   * An asynchronous continuation's job that stands no effect: the kernel's job wait (`ActivationRole.job`), numbered on
   * its element's job counter, due when CIB created it (`JobManager.java:77`; CIB gives it no due date,
   * `JobDeclaration.java:233`), and an incident with the job as subject once its retries are spent. Its side is its job
   * definition's configuration (`MessageJobDeclaration.ASYNC_BEFORE`, `ASYNC_AFTER`), and an `asyncAfter` job's flow the
   * transition its handler configuration stores (`MessageJobDeclaration.java:74-81`), which it keeps for no
   * `asyncBefore` job. An `asyncAfter` job that stores no transition is an element's with no outgoing flow, whose
   * `activity-end` configuration defers `ACTIVITY_END` (`AsyncAfterMessageJobDeclaration.java:26-31`; its completion
   * cleared the transition, `PvmAtomicOperationActivityInstanceEnd.java:60`): the kernel's `finish` job.
   */
  private void projectContinuation(
      Instance instance,
      CibSevenOccurrences occurrences,
      Projection projection,
      Job job,
      String configuration,
      String elementId,
      boolean executable,
      JobHandle handle) {
    var phase = JobPhase.BEFORE;
    String flow = null;
    if (MessageJobDeclaration.ASYNC_AFTER.equals(configuration)) {
      flow = new AsyncContinuationJobHandler()
          .newConfiguration(((JobEntity) job).getJobHandlerConfigurationRaw())
          .getTransitionId();
      phase = flow == null ? JobPhase.FINISH : JobPhase.AFTER;
    }
    var activation = occurrences.jobActivation(instance, elementId, job);
    // A Multi-Instance body's job is CIB's activity `<id>#multiInstanceBody`, which publishes as its element's.
    var publicId = elementId.endsWith(BpmnParse.MULTI_INSTANCE_BODY_ID_SUFFIX)
        ? elementId.substring(0, elementId.length() - BpmnParse.MULTI_INSTANCE_BODY_ID_SUFFIX.length())
        : elementId;
    projectJob(instance, projection, job, publicId, activation, ActivationRole.JOB, phase, flow, executable, handle);
  }

  /**
   * A job wait the kernel stands: `job` under the identity (`publicId`, `activation`, `role`), with its side and flow,
   * due when CIB created it (`JobManager.java:77`; CIB gives a continuation job no due date, `JobDeclaration.java:233`),
   * and an incident with the job as subject once its retries are spent. A continuation job's role is `job`; a
   * Multi-Instance instance's job (`JobPhase.INSTANCE`) stands on the instance's own element identity, numbered by
   * the instance's place in item order (CIB-OP-0008).
   */
  private void projectJob(
      Instance instance,
      Projection projection,
      Job job,
      String publicId,
      long activation,
      ActivationRole role,
      JobPhase phase,
      String flow,
      boolean executable,
      JobHandle handle) {
    var due = job.getDuedate() != null ? job.getDuedate() : job.getCreateTime();
    var dueMs = due.getTime() - logicalEpoch.getTime();
    var incidents =
        engine.getRuntimeService().createIncidentQuery().processInstanceId(instance.engineId()).list().stream()
            .filter(incident -> job.getId().equals(incident.getConfiguration()))
            .toList();
    if (incidents.size() > 1) {
      throw new IllegalStateException("Job " + job.getId() + " has more than one incident");
    }
    var seen = incidentsByJob.computeIfAbsent(job.getId(), ignored -> new LinkedHashSet<>());
    incidents.forEach(incident -> seen.add(incident.getId()));
    FailedJobIncident raw = null;
    if (incidents.isEmpty()) {
      projection.waits().add(
          wait(instance, publicId, activation, role, new JobDetail(phase, flow, dueMs), handle));
    } else {
      var incident = incidents.getFirst();
      raw =
          new FailedJobIncident(
              incident.getId(), incident.getIncidentType(), incident.getConfiguration(),
              incident.getProcessInstanceId(), incident.getActivityId(), incident.getCauseIncidentId(),
              incident.getRootCauseIncidentId());
      projection.waits().add(
          wait(
              instance, publicId, activation, role,
              new IncidentDetail(new IncidentJobSubject(phase, flow, dueMs), seen.size(), incidentsCancellable),
              handle));
    }
    projection.incidents().add(
        new IncidentJob(
            job.getId(), job.getRetries(), executable, job.getDuedate() != null, job.getProcessInstanceId(),
            handle.elementId(), raw));
  }

  private void projectEffect(
      Instance instance,
      CibSevenOccurrences occurrences,
      Projection projection,
      Job job,
      DelegatedTask task,
      boolean executable,
      JobHandle handle) {
    // A token no handler bean carries still waits at its job: CIB resolves the token only when the job runs
    // (`ServiceTaskDelegateExpressionActivityBehavior#performExecution`), so the wait is projected like any other and
    // the job's failure is CIB's answer (CIB-LIM-0051).
    var bound = effectBindings.effect(task.id(), task.declaredImplementation(), task.delegateExpression());
    var activation = occurrences.pendingActivation(instance, task.id(), job);
    projection.effects().add(
        new EffectJob(
            task.id(), activation, task.implementation(), bound.handler(), job.getRetries(), executable,
            job.getDuedate() != null));
    var incidents =
        engine.getRuntimeService().createIncidentQuery().processInstanceId(instance.engineId()).list().stream()
            .filter(incident -> job.getId().equals(incident.getConfiguration()))
            .toList();
    if (incidents.size() > 1) {
      throw new IllegalStateException("Job " + job.getId() + " has more than one incident");
    }
    var seen = incidentsByJob.computeIfAbsent(job.getId(), ignored -> new LinkedHashSet<>());
    incidents.forEach(incident -> seen.add(incident.getId()));
    // The asynchronous continuation runs the input mappings only when the job executes, so arguments are not
    // observable while the effect waits.
    var effect = new Effect(bound.protocol(), bound.operation(), List.of(), seen.size(), null);
    FailedJobIncident raw = null;
    if (incidents.isEmpty()) {
      projection.waits().add(wait(instance, task.id(), activation, new EffectDetail(effect), handle));
    } else {
      var incident = incidents.getFirst();
      raw =
          new FailedJobIncident(
              incident.getId(), incident.getIncidentType(), incident.getConfiguration(),
              incident.getProcessInstanceId(), incident.getActivityId(), incident.getCauseIncidentId(),
              incident.getRootCauseIncidentId());
      projection.waits().add(
          wait(
              instance, task.id(), activation,
              new IncidentDetail(effect, seen.size(), incidentsCancellable), handle));
    }
    projection.incidents().add(
        new IncidentJob(
            job.getId(), job.getRetries(), executable, job.getDuedate() != null, job.getProcessInstanceId(),
            task.id(), raw));
  }

  /**
   * A Service or Send Task whose delegate expression the runner's effect handler answers. `implementation` is the
   * model API's value, `##WebService` when absent; `declaredImplementation` is the attribute as written, null when
   * absent, which a binding matches exactly as the kernel reader does.
   */
  private record DelegatedTask(
      String id, String implementation, String declaredImplementation, String delegateExpression) {}

  private static ProjectedWait wait(
      Instance instance, String elementId, long activation, ScenarioProtocol.WaitDetail detail, Handle handle) {
    return wait(instance, elementId, activation, null, detail, handle);
  }

  private static ProjectedWait wait(
      Instance instance,
      String elementId,
      long activation,
      ActivationRole role,
      ScenarioProtocol.WaitDetail detail,
      Handle handle) {
    return new ProjectedWait(
        new OpenWait(
            new OccurrenceId(instance.stableId(), elementId, activation, role), instance.definition(), detail),
        handle);
  }

  private static String instant(Date date) {
    return date == null ? null : date.toInstant().toString();
  }

  /**
   * The firings left of a finite cycle, including the open one: the declared count less the chain's earlier firings,
   * as the kernel counts them (CIB keeps the declared count on every job of the chain). A chain past its count
   * (CIB-DEV-0006) has no value in the observation, so it fails the scenario rather than report a negative count.
   */
  static Recurrence remaining(Recurrence recurrence, long earlierFirings) {
    if (recurrence == null || recurrence.remaining() == null) {
      return recurrence;
    }
    var left = recurrence.remaining() - earlierFirings;
    if (left < 0) {
      throw new IllegalStateException("CIB chained a finite Timer cycle past its declared count of "
          + recurrence.remaining() + " (CIB-DEV-0006); the observation has no value for its remaining firings");
    }
    return new Recurrence(recurrence.periodMs(), recurrence.cron(), left);
  }

  /**
   * A timer's repetition from CIB's repeat expression: ISO `R[n]/[start/]period` or `R[n]/start/end`, whose period is
   * the distance of its two dates (`DurationHelper`), otherwise a cron expression.
   */
  static Recurrence recurrence(String repeat) {
    if (repeat == null || repeat.isEmpty()) {
      return null;
    }
    if (!repeat.startsWith("R")) {
      return new Recurrence(null, repeat, null);
    }
    var parts = repeat.split("/");
    var count = parts[0].substring(1);
    var last = parts[parts.length - 1];
    var period = last.startsWith("P")
        ? Duration.parse(last).toMillis()
        : Duration.between(OffsetDateTime.parse(parts[1]), OffsetDateTime.parse(last)).toMillis();
    return new Recurrence(period, null, count.isEmpty() ? null : Long.parseLong(count));
  }
}
