package org.bpmnlean.cibseven;

import com.fasterxml.jackson.annotation.JsonCreator;
import com.fasterxml.jackson.annotation.JsonIgnoreProperties;
import com.fasterxml.jackson.annotation.JsonInclude;
import com.fasterxml.jackson.annotation.JsonProperty;
import com.fasterxml.jackson.annotation.JsonSubTypes;
import com.fasterxml.jackson.annotation.JsonTypeInfo;
import com.fasterxml.jackson.annotation.JsonValue;
import com.fasterxml.jackson.databind.JsonNode;
import java.util.List;
import java.util.Objects;

/**
 * Transport types of the scenario and canonical-result contracts
 * (`contracts/schemas/scenario.schema.json`, `canonical-result.schema.json`).
 *
 * <p>The canonical trace contains only stable, observable semantic facts. Engine-generated identifiers and the PVM
 * projection belong in diagnostics.
 */
public final class ScenarioProtocol {

  public static final String SCENARIO_KIND = "scenario";
  public static final String SCENARIO_RESULT_KIND = "scenarioResult";
  public static final String SCENARIO_HARNESS_FAILURE_KIND = "scenarioHarnessFailure";
  /** The harness failure text of the scenario during which the JVM exhausted its heap, ending its batch. */
  public static final String SCENARIO_HEAP_EXHAUSTED = "CIB_SCENARIO_HEAP_EXHAUSTED";
  static final long MAX_SAFE_WIRE_INTEGER = 9007199254740991L;

  private ScenarioProtocol() {}

  public enum CommandOutcome implements ScenarioWireValue {
    COMMITTED("committed"),
    ROLLED_BACK("rolledBack"),
    REJECTED("rejected"),
    SEMANTIC_FAILURE("semanticFailure"),
    UNSUPPORTED("unsupported");

    private final String wireValue;

    CommandOutcome(String wireValue) {
      this.wireValue = wireValue;
    }

    @Override
    @JsonValue
    public String wireValue() {
      return wireValue;
    }

    @JsonCreator
    public static CommandOutcome fromWireValue(String value) {
      return ScenarioWireValue.parse(CommandOutcome.class, value);
    }
  }

  public enum ProcessStatus implements ScenarioWireValue {
    RUNNING("running"),
    COMPLETED("completed"),
    CANCELLED("cancelled"),
    FAILED("failed");

    private final String wireValue;

    ProcessStatus(String wireValue) {
      this.wireValue = wireValue;
    }

    @Override
    @JsonValue
    public String wireValue() {
      return wireValue;
    }

    @JsonCreator
    public static ProcessStatus fromWireValue(String value) {
      return ScenarioWireValue.parse(ProcessStatus.class, value);
    }
  }

  /** The input that closes an open wait; a conditional wait has none. */
  public enum InputKind implements ScenarioWireValue {
    COMMAND("command"),
    DELIVER("deliver"),
    TIMER_FIRE("timerFire"),
    EFFECT_RESULT("effectResult");

    private final String wireValue;

    InputKind(String wireValue) {
      this.wireValue = wireValue;
    }

    @Override
    @JsonValue
    public String wireValue() {
      return wireValue;
    }

    @JsonCreator
    public static InputKind fromWireValue(String value) {
      return ScenarioWireValue.parse(InputKind.class, value);
    }
  }

  // ---------- scenario ----------

  public record ScenarioDefinition(
      String kind,
      String id,
      String profile,
      BpmnResource bpmn,
      List<Stimulus> stimuli,
      @JsonInclude(JsonInclude.Include.NON_NULL) Options options,
      Provenance provenance) {

    public ScenarioDefinition {
      Objects.requireNonNull(kind, "kind");
      Objects.requireNonNull(id, "id");
      Objects.requireNonNull(profile, "profile");
      Objects.requireNonNull(bpmn, "bpmn");
      stimuli = List.copyOf(stimuli);
      Objects.requireNonNull(provenance, "provenance");
    }

    Options declaredOptions() {
      return options == null ? new Options(null) : options;
    }
  }

  /** Host-environment options a target runner needs to realize the scenario; never an expected answer. */
  public record Options(@JsonInclude(JsonInclude.Include.NON_NULL) Incidents incidents) {
    boolean incidentsEnabled() {
      return incidents != null;
    }

    boolean incidentsCancellable() {
      return incidents != null && incidents.cancellable();
    }
  }

  public record Incidents(boolean cancellable) {}

  /** The model resource; `decisions` names the DMN resources deployed with it, absent rather than empty. */
  public record BpmnResource(
      String id,
      String relativePath,
      String sha256,
      SourceOverlayIdentity sourceOverlay,
      @JsonInclude(JsonInclude.Include.NON_NULL) List<DecisionResource> decisions) {
    public BpmnResource {
      Objects.requireNonNull(id, "id");
      Objects.requireNonNull(relativePath, "relativePath");
      Objects.requireNonNull(sha256, "sha256");
      if (decisions != null && decisions.isEmpty()) {
        throw new IllegalArgumentException("decisions is absent rather than empty");
      }
      decisions = decisions == null ? null : List.copyOf(decisions);
    }

    List<DecisionResource> declaredDecisions() {
      return decisions == null ? List.of() : decisions;
    }
  }

  /** One DMN resource bound by its exact bytes (`scenario.schema.json#/$defs/decisionResource`). */
  public record DecisionResource(String relativePath, String sha256) {
    public DecisionResource {
      Objects.requireNonNull(relativePath, "relativePath");
      Objects.requireNonNull(sha256, "sha256");
    }
  }

  public record SourceOverlayIdentity(String id, String sha256) {
    public SourceOverlayIdentity {
      Objects.requireNonNull(id, "id");
      Objects.requireNonNull(sha256, "sha256");
      if (id.isEmpty() || !sha256.matches("[0-9a-f]{64}")) {
        throw new IllegalArgumentException(
            "source overlay identity requires a nonempty id and lowercase SHA-256");
      }
    }
  }

  public record Provenance(
      List<String> normativeRefs, String cibRevision, List<String> cibRefs) {
    public Provenance {
      normativeRefs = List.copyOf(normativeRefs);
      Objects.requireNonNull(cibRevision, "cibRevision");
      cibRefs = List.copyOf(cibRefs);
    }
  }

  /**
   * The counter an occurrence is numbered on; absent on the wire for the element's own counter. The published reference's
   * roles (`scenario.schema.json#/$defs/publishedOccurrenceId`), which scripts/occurrence-role-schema.test.ts holds this
   * enum to: an Error exit's compensation-run trigger is named among a handler failure's related occurrences.
   */
  public enum ActivationRole implements ScenarioWireValue {
    MULTI_INSTANCE_BODY("multiInstanceBody"),
    JOB("job"),
    ERROR_EXIT("errorExit");

    private final String wireValue;

    ActivationRole(String wireValue) {
      this.wireValue = wireValue;
    }

    @Override
    @JsonValue
    public String wireValue() {
      return wireValue;
    }

    @JsonCreator
    public static ActivationRole fromWireValue(String value) {
      return ScenarioWireValue.parse(ActivationRole.class, value);
    }
  }

  public record OccurrenceId(
      String processInstanceId,
      String elementId,
      long activation,
      @JsonInclude(JsonInclude.Include.NON_NULL) ActivationRole role) {
    public OccurrenceId {
      Objects.requireNonNull(processInstanceId, "processInstanceId");
      Objects.requireNonNull(elementId, "elementId");
      if (activation < 1 || activation > MAX_SAFE_WIRE_INTEGER) {
        throw new IllegalArgumentException("activation must be a positive safe wire integer");
      }
    }

    public OccurrenceId(String processInstanceId, String elementId, long activation) {
      this(processInstanceId, elementId, activation, null);
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = OperationMessageChannel.class, name = "operationMessage"),
    @JsonSubTypes.Type(value = DirectMessageChannel.class, name = "directMessage"),
    @JsonSubTypes.Type(value = UnspecifiedMessageChannel.class, name = "unspecifiedMessage")
  })
  public sealed interface MessageChannel
      permits OperationMessageChannel, DirectMessageChannel, UnspecifiedMessageChannel {}

  public record OperationMessageChannel(
      String interfaceId, String interfaceOperationId, String messageId) implements MessageChannel {
    public OperationMessageChannel {
      Objects.requireNonNull(interfaceId, "interfaceId");
      Objects.requireNonNull(interfaceOperationId, "interfaceOperationId");
      Objects.requireNonNull(messageId, "messageId");
    }
  }

  public record DirectMessageChannel(String messageId) implements MessageChannel {
    public DirectMessageChannel {
      Objects.requireNonNull(messageId, "messageId");
    }
  }

  /** The field-free channel of a Receive Task without a Message (`CIB-INT-0004`). */
  public record UnspecifiedMessageChannel() implements MessageChannel {}

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = Start.class, name = "start"),
    @JsonSubTypes.Type(value = Command.class, name = "command"),
    @JsonSubTypes.Type(value = Deliver.class, name = "deliver"),
    @JsonSubTypes.Type(value = TimerFire.class, name = "timerFire"),
    @JsonSubTypes.Type(value = EffectResult.class, name = "effectResult"),
    @JsonSubTypes.Type(value = CancelInstance.class, name = "cancelInstance")
  })
  public sealed interface Stimulus permits Start, Command, Deliver, TimerFire, EffectResult, CancelInstance {
    String commandId();

    /**
     * The input's logical time (`scenario.schema.json#/$defs/logicalTime`): the clock advances to it before the input
     * applies and never runs backward; absent leaves the clock where it is. A Timer firing's `at` is the later time the
     * host woke at.
     */
    Long at();

    /**
     * The user the input's call is authenticated as (`scenario.schema.json#/$defs/issuer`); absent, the call is
     * unauthenticated. The runner authenticates only the call itself ({@link CibSevenAuthentication}).
     */
    Issuer issuer();
  }

  /**
   * An issuing user: CIB's `IdentityService#setAuthentication(userId, groupIds)`, whose absent group list
   * (`groupIds` null) differs from an empty one.
   */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record Issuer(String userId, List<String> groupIds) {
    public Issuer {
      Objects.requireNonNull(userId, "userId");
      groupIds = groupIds == null ? null : List.copyOf(groupIds);
    }
  }

  /**
   * Refuses an issuer on an input CIB runs as its job executor, which authenticates no user (`ExecuteJobsCmd.java:92-123`
   * clears the authentication after every job it runs): a Timer firing, and an effect result, whose continuation is a
   * job (CIB-EXT-0001). The input has no CIB form, so the scenario fails as a harness failure rather than as an answer.
   */
  static void requireNoIssuer(Issuer issuer, String input) {
    if (issuer != null) {
      throw new IllegalArgumentException("CIB runs a " + input + " as its job executor, which authenticates no user");
    }
  }

  /** A logical time as the wire states it: absent, or a non-negative safe integer. */
  static Long requireLogicalTime(Long at) {
    if (at != null && (at < 0 || at > MAX_SAFE_WIRE_INTEGER)) {
      throw new IllegalArgumentException("at must be a non-negative safe wire integer");
    }
    return at;
  }

  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record Start(
      String commandId,
      String instanceId,
      String startEvent,
      StartTrigger trigger,
      String businessKey,
      List<VariableBinding> variables,
      Long at,
      Issuer issuer) implements Stimulus {
    public Start {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(instanceId, "instanceId");
      variables = ScenarioVariableBindings.requireCanonical(variables, "variables");
      requireLogicalTime(at);
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = NoneStart.class, name = "none"),
    @JsonSubTypes.Type(value = TimerStart.class, name = "timer"),
    @JsonSubTypes.Type(value = MessageStart.class, name = "message"),
    @JsonSubTypes.Type(value = SignalStart.class, name = "signal"),
    @JsonSubTypes.Type(value = ConditionStart.class, name = "condition")
  })
  public sealed interface StartTrigger
      permits NoneStart, TimerStart, MessageStart, SignalStart, ConditionStart {}

  public record NoneStart() implements StartTrigger {}

  public record TimerStart(long logicalTimeMs) implements StartTrigger {}

  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record MessageStart(MessageChannel channel, VariableValue payload) implements StartTrigger {
    public MessageStart {
      Objects.requireNonNull(channel, "channel");
    }
  }

  /** A Signal start names its Signal by `name` or by `signalRef`, exactly one of them. */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record SignalStart(String name, SignalRef signalRef, List<VariableBinding> variables) implements StartTrigger {
    public SignalStart {
      requireOneSignalAddress(name, signalRef);
      variables = ScenarioVariableBindings.requireCanonical(variables, "variables");
    }
  }

  /**
   * A Signal addressed by the QName of its definition (`scenario.schema.json#/$defs/signalRef`): the Signal element's id
   * and, when its Definitions have one, their `targetNamespace`.
   */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record SignalRef(String id, String namespace) {
    public SignalRef {
      if (id == null || id.isEmpty()) {
        throw new IllegalArgumentException("signalRef id must be non-empty");
      }
    }
  }

  static void requireOneSignalAddress(String name, SignalRef signalRef) {
    if ((name == null) == (signalRef == null) || (name != null && name.isEmpty())) {
      throw new IllegalArgumentException("A Signal is addressed by exactly one non-empty name or signalRef");
    }
  }

  public record ConditionStart() implements StartTrigger {}

  /** A command names an occurrence or, a variable command alone, a process instance: exactly one of them. */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record Command(
      String commandId,
      OccurrenceId occurrence,
      String processInstanceId,
      CommandAction action,
      Long at,
      Issuer issuer)
      implements Stimulus {
    public Command {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(action, "action");
      if ((occurrence == null) == (processInstanceId == null)) {
        throw new IllegalArgumentException("A command names exactly one occurrence or processInstanceId");
      }
      if (processInstanceId != null && !(action instanceof SetVariables) && !(action instanceof RemoveVariables)) {
        throw new IllegalArgumentException("Only a variable command names a processInstanceId");
      }
      requireLogicalTime(at);
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = CompleteUserTask.class, name = "completeUserTask"),
    @JsonSubTypes.Type(value = RetryIncident.class, name = "retryIncident"),
    @JsonSubTypes.Type(value = CancelIncidentProcess.class, name = "cancelIncidentProcess"),
    @JsonSubTypes.Type(value = SetVariables.class, name = "setVariables"),
    @JsonSubTypes.Type(value = RemoveVariables.class, name = "removeVariables")
  })
  public sealed interface CommandAction
      permits CompleteUserTask, RetryIncident, CancelIncidentProcess, SetVariables, RemoveVariables {}

  public record CompleteUserTask(List<VariableBinding> values) implements CommandAction {
    public CompleteUserTask {
      values = ScenarioVariableBindings.requireCanonical(values, "values");
    }
  }

  /** {@code generation} names the open incident the command resolves; another generation is stale. */
  public record RetryIncident(long generation) implements CommandAction {}

  /** {@code generation} names the open incident the command resolves; another generation is stale. */
  public record CancelIncidentProcess(long generation) implements CommandAction {}

  public record SetVariables(List<VariableBinding> values) implements CommandAction {
    public SetVariables {
      values = ScenarioVariableBindings.requireCanonical(values, "values");
    }
  }

  public record RemoveVariables(List<String> names) implements CommandAction {
    public RemoveVariables {
      names = List.copyOf(names);
    }
  }

  /**
   * `variables`, `localVariables` and `triggeredScopeVariables`, each absent on the wire when empty, are the ones the
   * delivery carries beside its payload, for CIB's `setVariables`, `setVariablesLocal` and `setVariablesToTriggeredScope`.
   */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record Deliver(
      String commandId,
      OccurrenceId occurrence,
      DeliveryTrigger trigger,
      List<CorrelationMatch> correlation,
      VariableValue payload,
      List<VariableBinding> variables,
      List<VariableBinding> localVariables,
      List<VariableBinding> triggeredScopeVariables,
      Long at,
      Issuer issuer) implements Stimulus {
    public Deliver {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(occurrence, "occurrence");
      Objects.requireNonNull(trigger, "trigger");
      correlation = correlation == null ? null : List.copyOf(correlation);
      variables = variables == null ? null : ScenarioVariableBindings.requireCanonical(variables, "variables");
      localVariables = localVariables == null
          ? null
          : ScenarioVariableBindings.requireCanonical(localVariables, "localVariables");
      triggeredScopeVariables = triggeredScopeVariables == null
          ? null
          : ScenarioVariableBindings.requireCanonical(triggeredScopeVariables, "triggeredScopeVariables");
      requireLogicalTime(at);
    }

    List<VariableBinding> declaredVariables() {
      return variables == null ? List.of() : variables;
    }

    List<VariableBinding> declaredLocalVariables() {
      return localVariables == null ? List.of() : localVariables;
    }

    List<VariableBinding> declaredTriggeredScopeVariables() {
      return triggeredScopeVariables == null ? List.of() : triggeredScopeVariables;
    }

    List<CorrelationMatch> declaredCorrelation() {
      return correlation == null ? List.of() : correlation;
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = MessageDelivery.class, name = "message"),
    @JsonSubTypes.Type(value = SignalDelivery.class, name = "signal")
  })
  public sealed interface DeliveryTrigger permits MessageDelivery, SignalDelivery {}

  public record MessageDelivery(MessageChannel channel) implements DeliveryTrigger {
    public MessageDelivery {
      Objects.requireNonNull(channel, "channel");
    }
  }

  /** A Signal delivery names its Signal by `name` or by `signalRef`, exactly one of them. */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record SignalDelivery(String name, SignalRef signalRef) implements DeliveryTrigger {
    public SignalDelivery {
      requireOneSignalAddress(name, signalRef);
    }
  }

  public record CorrelationMatch(CorrelationTarget target, VariableValue expected) {
    public CorrelationMatch {
      Objects.requireNonNull(target, "target");
      Objects.requireNonNull(expected, "expected");
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = ProcessVariableTarget.class, name = "processVariable"),
    @JsonSubTypes.Type(value = LocalVariableTarget.class, name = "localVariable"),
    @JsonSubTypes.Type(value = BusinessKeyTarget.class, name = "businessKey"),
    @JsonSubTypes.Type(value = ProcessInstanceTarget.class, name = "processInstance")
  })
  public sealed interface CorrelationTarget
      permits ProcessVariableTarget, LocalVariableTarget, BusinessKeyTarget, ProcessInstanceTarget {}

  public record ProcessVariableTarget(String name) implements CorrelationTarget {}

  public record LocalVariableTarget(String name) implements CorrelationTarget {}

  public record BusinessKeyTarget() implements CorrelationTarget {}

  public record ProcessInstanceTarget() implements CorrelationTarget {}

  /**
   * `logicalTimeMs` names the deadline fired; `at`, when present, is the later logical time the host woke at (a Timer
   * already due when armed, PC-TIMER-01).
   */
  public record TimerFire(
      String commandId,
      OccurrenceId occurrence,
      long logicalTimeMs,
      @JsonInclude(JsonInclude.Include.NON_NULL) Long at,
      @JsonInclude(JsonInclude.Include.NON_NULL) Issuer issuer)
      implements Stimulus {
    public TimerFire {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(occurrence, "occurrence");
      if (logicalTimeMs < 0 || logicalTimeMs > MAX_SAFE_WIRE_INTEGER) {
        throw new IllegalArgumentException("logicalTimeMs must be a non-negative safe wire integer");
      }
      requireLogicalTime(at);
      requireNoIssuer(issuer, "Timer firing");
    }

    public TimerFire(String commandId, OccurrenceId occurrence, long logicalTimeMs) {
      this(commandId, occurrence, logicalTimeMs, null, null);
    }

    /** The logical time the firing runs at. */
    public long firedAtMs() {
      return at == null ? logicalTimeMs : at;
    }
  }

  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record EffectResult(String commandId, OccurrenceId occurrence, EffectOutcome outcome, Long at, Issuer issuer)
      implements Stimulus {
    public EffectResult {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(occurrence, "occurrence");
      Objects.requireNonNull(outcome, "outcome");
      requireLogicalTime(at);
      requireNoIssuer(issuer, "effect result");
    }
  }

  /**
   * An operator's deletion of the process instance it names, the root or a called one, in the one form CIB's REST
   * interface calls it (`ProcessInstanceResourceImpl.java:69-81`) when the request sets no option: externally terminated,
   * skipping nothing. A scenario states `externallyTerminated: true`, since CIB's Java overloads without the flag mean
   * `false`; every other form is refused, so none runs as this one.
   */
  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record CancelInstance(
      String commandId,
      String processInstanceId,
      Boolean skipSubprocesses,
      Boolean skipCustomListeners,
      Boolean skipIoMappings,
      Boolean externallyTerminated,
      Long at,
      Issuer issuer) implements Stimulus {
    public CancelInstance {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(processInstanceId, "processInstanceId");
      if (!Boolean.TRUE.equals(externallyTerminated)
          || Boolean.TRUE.equals(skipSubprocesses)
          || Boolean.TRUE.equals(skipCustomListeners)
          || Boolean.TRUE.equals(skipIoMappings)) {
        throw new IllegalArgumentException("cancelInstance runs only externally terminated and without a skip option");
      }
      requireLogicalTime(at);
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = EffectSuccess.class, name = "success"),
    @JsonSubTypes.Type(value = BusinessFailure.class, name = "businessFailure"),
    @JsonSubTypes.Type(value = TechnicalFailure.class, name = "technicalFailure")
  })
  public sealed interface EffectOutcome permits EffectSuccess, BusinessFailure, TechnicalFailure {}

  public record EffectSuccess(List<VariableBinding> outputs) implements EffectOutcome {
    public EffectSuccess {
      outputs = ScenarioVariableBindings.requireCanonical(outputs, "outputs");
    }
  }

  @JsonInclude(JsonInclude.Include.NON_NULL)
  public record BusinessFailure(String code, String message, List<VariableBinding> outputs)
      implements EffectOutcome {
    public BusinessFailure {
      if (code == null || code.isEmpty()) {
        throw new IllegalArgumentException("BPMN Error code must be non-empty");
      }
      if (message != null && message.isEmpty()) {
        throw new IllegalArgumentException("BPMN Error message must be absent or non-empty");
      }
      outputs = ScenarioVariableBindings.requireCanonical(outputs, "outputs");
    }
  }

  public record TechnicalFailure() implements EffectOutcome {}

  // ---------- values ----------

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = StringValue.class, name = "string"),
    @JsonSubTypes.Type(value = BooleanValue.class, name = "boolean"),
    @JsonSubTypes.Type(value = IntegerValue.class, name = "integer"),
    @JsonSubTypes.Type(value = StringListValue.class, name = "stringList"),
    @JsonSubTypes.Type(value = NullValue.class, name = "null"),
    @JsonSubTypes.Type(value = DecimalValue.class, name = "decimal"),
    @JsonSubTypes.Type(value = DoubleValue.class, name = "double"),
    @JsonSubTypes.Type(value = DateValue.class, name = "date"),
    @JsonSubTypes.Type(value = ListValue.class, name = "list"),
    @JsonSubTypes.Type(value = MapValue.class, name = "map")
  })
  public sealed interface VariableValue
      permits StringValue,
          BooleanValue,
          IntegerValue,
          StringListValue,
          NullValue,
          DecimalValue,
          DoubleValue,
          DateValue,
          ListValue,
          MapValue {}

  public record StringValue(String value) implements VariableValue {
    public StringValue {
      Objects.requireNonNull(value, "value");
    }
  }

  public record BooleanValue(Boolean value) implements VariableValue {
    public BooleanValue {
      Objects.requireNonNull(value, "value");
    }
  }

  /**
   * An Integer and the Java class its `carrier` names, which the engine stores and Java `equals` observes; null when it
   * names none, which the engine receives as `Long` (CIB-CFG-0009). An observed Integer names none.
   */
  public record IntegerValue(long value, @JsonInclude(JsonInclude.Include.NON_NULL) IntegerCarrier carrier)
      implements VariableValue {
    public IntegerValue {
      ScenarioVariableValueProjection.requireInteger(value, carrier);
    }

    public IntegerValue(long value) {
      this(value, null);
    }

    /**
     * The wire form, read as a tree member so that an explicit null class is refused as the kernel's `intClassOf`
     * refuses it, while an absent one stays the one spelling of none.
     */
    @JsonCreator
    static IntegerValue fromWire(@JsonProperty("value") long value, @JsonProperty("carrier") JsonNode carrier) {
      if (carrier == null) {
        return new IntegerValue(value, null);
      }
      if (!carrier.isTextual()) {
        throw new IllegalArgumentException("integer carrier must be absent or a class name");
      }
      return new IntegerValue(value, IntegerCarrier.fromWireValue(carrier.textValue()));
    }
  }

  /** The scenario schema's `integerCarrier`: the Java class of an Integer, each bounding its value to its range. */
  public enum IntegerCarrier implements ScenarioWireValue {
    INTEGER("integer", Integer.MIN_VALUE, Integer.MAX_VALUE),
    LONG("long", Long.MIN_VALUE, Long.MAX_VALUE),
    SHORT("short", Short.MIN_VALUE, Short.MAX_VALUE);

    private final String wireValue;
    private final long minimum;
    private final long maximum;

    IntegerCarrier(String wireValue, long minimum, long maximum) {
      this.wireValue = wireValue;
      this.minimum = minimum;
      this.maximum = maximum;
    }

    /** Whether the class holds `value`. */
    boolean holds(long value) {
      return minimum <= value && value <= maximum;
    }

    @Override
    @JsonValue
    public String wireValue() {
      return wireValue;
    }

    @JsonCreator
    public static IntegerCarrier fromWireValue(String value) {
      return ScenarioWireValue.parse(IntegerCarrier.class, value);
    }
  }

  public record StringListValue(List<String> value) implements VariableValue {
    public StringListValue {
      value = ScenarioVariableValueProjection.requireStringListValue(value);
    }
  }

  public record NullValue() implements VariableValue {}

  public record DecimalValue(String coefficient, int scale) implements VariableValue {
    public DecimalValue {
      ScenarioVariableValueProjection.requireDecimal(coefficient, scale);
    }
  }

  /** A Java double by its IEEE 754 binary64 bits as an unsigned decimal text, which the kernel's value codec writes. */
  public record DoubleValue(String bits) implements VariableValue {
    public DoubleValue {
      ScenarioVariableValueProjection.requireDouble(bits);
    }
  }

  /** A Java Date by its milliseconds after 1970-01-01T00:00:00Z as a signed decimal text. */
  public record DateValue(String epochMs) implements VariableValue {
    public DateValue {
      ScenarioVariableValueProjection.requireDate(epochMs);
    }
  }

  /** A structured List; its wire shape is checked over the whole root value by the binding. */
  public record ListValue(List<VariableValue> value) implements VariableValue {
    public ListValue {
      value = List.copyOf(value);
    }
  }

  /** A structured Map as entries in Unicode scalar key order, the order the wire schema requires. */
  public record MapValue(List<MapEntry> value) implements VariableValue {
    public MapValue {
      value = List.copyOf(value);
    }
  }

  public record MapEntry(String name, VariableValue value) {
    public MapEntry {
      Objects.requireNonNull(name, "name");
      Objects.requireNonNull(value, "value");
    }
  }

  public record VariableBinding(String name, VariableValue value) {
    public VariableBinding {
      if (name == null || name.isEmpty()) {
        throw new IllegalArgumentException("variable binding name must be non-empty");
      }
      Objects.requireNonNull(value, "value");
      ScenarioVariableValueProjection.requireWireValue(value);
      ScenarioVariableValueProjection.requireBindingSize(name, value);
    }
  }

  // ---------- canonical result ----------

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = DeploymentObservation.class, name = "deployment"),
    @JsonSubTypes.Type(value = CommandObservation.class, name = "command"),
    @JsonSubTypes.Type(value = StateObservation.class, name = "state")
  })
  public sealed interface CanonicalObservation
      permits DeploymentObservation, CommandObservation, StateObservation {}

  public record DeploymentObservation(
      CommandOutcome outcome, @JsonInclude(JsonInclude.Include.NON_NULL) String code)
      implements CanonicalObservation {
    public DeploymentObservation {
      Objects.requireNonNull(outcome, "outcome");
    }
  }

  /** CIB has no stable refusal code, so this runner never writes `code`. */
  public record CommandObservation(
      String commandId, CommandOutcome outcome, @JsonInclude(JsonInclude.Include.NON_NULL) String code)
      implements CanonicalObservation {
    public CommandObservation {
      Objects.requireNonNull(commandId, "commandId");
      Objects.requireNonNull(outcome, "outcome");
    }

    public CommandObservation(String commandId, CommandOutcome outcome) {
      this(commandId, outcome, null);
    }
  }

  public record StateObservation(
      String instanceId,
      ProcessStatus status,
      long logicalTimeMs,
      List<VariableBinding> variables,
      @JsonInclude(JsonInclude.Include.NON_NULL) InstanceFailure failure,
      List<OpenWait> openWaits)
      implements CanonicalObservation {
    public StateObservation {
      Objects.requireNonNull(instanceId, "instanceId");
      Objects.requireNonNull(status, "status");
      if (logicalTimeMs < 0 || logicalTimeMs > MAX_SAFE_WIRE_INTEGER) {
        throw new IllegalArgumentException("logicalTimeMs must be a non-negative safe wire integer");
      }
      variables = List.copyOf(variables);
      openWaits = List.copyOf(openWaits);
    }
  }

  public record InstanceFailure(
      String code, String message, OccurrenceId occurrence, List<RelatedOccurrence> related) {}

  public record RelatedOccurrence(String name, OccurrenceId occurrence) {}

  /** `deployment` is the deploy ordinal of the deployment that carries the called process. */
  public record DefinitionRef(
      String key,
      Long version,
      String versionTag,
      Long deployment,
      String tenant,
      String sourceSha256) {
    public DefinitionRef {
      Objects.requireNonNull(key, "key");
    }
  }

  /** One open wait; `input` is derived from the detail, so it is written but never read back. */
  @JsonIgnoreProperties(value = "input", allowGetters = true)
  public record OpenWait(OccurrenceId id, DefinitionRef definition, WaitDetail detail) {
    public OpenWait {
      Objects.requireNonNull(id, "id");
      Objects.requireNonNull(detail, "detail");
    }

    @JsonProperty("input")
    public InputKind input() {
      return detail.input();
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = UserTaskDetail.class, name = "userTask"),
    @JsonSubTypes.Type(value = MessageDetail.class, name = "message"),
    @JsonSubTypes.Type(value = SignalDetail.class, name = "signal"),
    @JsonSubTypes.Type(value = ConditionalDetail.class, name = "conditional"),
    @JsonSubTypes.Type(value = TimerDetail.class, name = "timer"),
    @JsonSubTypes.Type(value = EffectDetail.class, name = "effect"),
    @JsonSubTypes.Type(value = IncidentDetail.class, name = "incident"),
    @JsonSubTypes.Type(value = JobDetail.class, name = "job")
  })
  public sealed interface WaitDetail
      permits UserTaskDetail,
          MessageDetail,
          SignalDetail,
          ConditionalDetail,
          TimerDetail,
          EffectDetail,
          IncidentDetail,
          JobDetail {
    InputKind input();

    /** The `kind` wire name, the last key of the canonical wait order. */
    String kindName();
  }

  public record FormField(String key, String type) {}

  /** `description` is omitted when null, as the kernel publishes a description only where its profile selects one. */
  public record UserTaskDetail(
      String name,
      @JsonInclude(JsonInclude.Include.NON_NULL) String description,
      String assignee,
      List<String> candidateUsers,
      List<String> candidateGroups,
      String formKey,
      List<FormField> formFields,
      String dueDate,
      String followUpDate,
      String priority,
      List<VariableBinding> inputs)
      implements WaitDetail {
    public UserTaskDetail {
      candidateUsers = List.copyOf(candidateUsers);
      candidateGroups = List.copyOf(candidateGroups);
      formFields = List.copyOf(formFields);
      inputs = List.copyOf(inputs);
    }

    @Override
    public InputKind input() {
      return InputKind.COMMAND;
    }

    @Override
    public String kindName() {
      return "userTask";
    }
  }

  public record MessageDetail(MessageChannel channel, boolean payload, List<String> criteria)
      implements WaitDetail {
    public MessageDetail {
      Objects.requireNonNull(channel, "channel");
      criteria = List.copyOf(criteria);
    }

    @Override
    public InputKind input() {
      return InputKind.DELIVER;
    }

    @Override
    public String kindName() {
      return "message";
    }
  }

  public record SignalDetail(String name, boolean payload) implements WaitDetail {
    @Override
    public InputKind input() {
      return InputKind.DELIVER;
    }

    @Override
    public String kindName() {
      return "signal";
    }
  }

  public record ConditionalDetail(String variableName, List<String> variableEvents, Boolean lastValue)
      implements WaitDetail {
    public ConditionalDetail {
      variableEvents = List.copyOf(variableEvents);
    }

    @Override
    public InputKind input() {
      return null;
    }

    @Override
    public String kindName() {
      return "conditional";
    }
  }

  public record Recurrence(Long periodMs, String cron, Long remaining) {}

  public record TimerDetail(long deadlineMs, Recurrence recurrence) implements WaitDetail {
    public TimerDetail {
      if (deadlineMs < 0 || deadlineMs > MAX_SAFE_WIRE_INTEGER) {
        throw new IllegalArgumentException("deadlineMs must be a non-negative safe wire integer");
      }
    }

    @Override
    public InputKind input() {
      return InputKind.TIMER_FIRE;
    }

    @Override
    public String kindName() {
      return "timer";
    }
  }

  public record SendDescriptor(String recipient, List<VariableBinding> correlation) {}

  /** An effect's descriptor and arguments; `failures` counts the incidents this occurrence has had. */
  public record Effect(
      String protocol,
      String operation,
      List<VariableBinding> arguments,
      long failures,
      SendDescriptor send) {
    public Effect {
      Objects.requireNonNull(protocol, "protocol");
      Objects.requireNonNull(operation, "operation");
      arguments = List.copyOf(arguments);
    }
  }

  public record EffectDetail(
      String protocol,
      String operation,
      List<VariableBinding> arguments,
      long failures,
      SendDescriptor send)
      implements WaitDetail {
    public EffectDetail {
      Objects.requireNonNull(protocol, "protocol");
      Objects.requireNonNull(operation, "operation");
      arguments = List.copyOf(arguments);
    }

    EffectDetail(Effect effect) {
      this(effect.protocol(), effect.operation(), effect.arguments(), effect.failures(), effect.send());
    }

    @Override
    public InputKind input() {
      return InputKind.EFFECT_RESULT;
    }

    @Override
    public String kindName() {
      return "effect";
    }
  }

  /** The failed job an incident replaces: what its job wait publishes (`JobDetail`). */
  public record IncidentJobSubject(JobPhase phase, String flow, long dueMs) {
    public IncidentJobSubject {
      requireJob(phase, flow, dueMs);
    }
  }

  private static void requireJob(JobPhase phase, String flow, long dueMs) {
    if (phase == null || (phase == JobPhase.AFTER) == (flow == null) || flow != null && flow.isEmpty()) {
      throw new IllegalArgumentException("only an after job has a flow, a non-empty one");
    }
    if (dueMs < 0 || dueMs > MAX_SAFE_WIRE_INTEGER) {
      throw new IllegalArgumentException("dueMs must be a non-negative safe wire integer");
    }
  }

  /** The Timer whose failed job an incident replaces: its due time and, for a cycle, its recurrence. */
  public record IncidentTimerSubject(long deadlineMs, Recurrence recurrence) {}

  /** An incident names its subject by exactly one member: the failed effect, the failed job or the failed Timer. */
  public record IncidentDetail(
      @JsonInclude(JsonInclude.Include.NON_NULL) Effect effect,
      @JsonInclude(JsonInclude.Include.NON_NULL) IncidentJobSubject job,
      @JsonInclude(JsonInclude.Include.NON_NULL) IncidentTimerSubject timer,
      long generation,
      boolean cancellable)
      implements WaitDetail {
    public IncidentDetail {
      if ((effect != null ? 1 : 0) + (job != null ? 1 : 0) + (timer != null ? 1 : 0) != 1) {
        throw new IllegalArgumentException("an incident names exactly one subject");
      }
      if (generation < 1) {
        throw new IllegalArgumentException("incident generation must be positive");
      }
    }

    public IncidentDetail(Effect effect, long generation, boolean cancellable) {
      this(effect, null, null, generation, cancellable);
    }

    public IncidentDetail(IncidentJobSubject job, long generation, boolean cancellable) {
      this(null, job, null, generation, cancellable);
    }

    public IncidentDetail(IncidentTimerSubject timer, long generation, boolean cancellable) {
      this(null, null, timer, generation, cancellable);
    }

    @Override
    public InputKind input() {
      return InputKind.COMMAND;
    }

    @Override
    public String kindName() {
      return "incident";
    }
  }

  /**
   * Which side of its element a job stands on: in place of an arrival (`asyncBefore`), after its completion, for an
   * element with no outgoing flow after its completion with its path's end deferred (`finish`), or in place of a
   * Multi-Instance instance's begin, its loop's `asyncBefore` (`instance`, R-01), on the instance's own identity, or after a
   * Multi-Instance instance's completion, its loop's `asyncAfter` (`instanceAfter`, R-04), whose run counts the instance.
   */
  public enum JobPhase implements ScenarioWireValue {
    BEFORE("before"),
    AFTER("after"),
    FINISH("finish"),
    INSTANCE("instance"),
    INSTANCE_AFTER("instanceAfter"),
    DELIVERY("delivery");

    private final String wireValue;

    JobPhase(String wireValue) {
      this.wireValue = wireValue;
    }

    @Override
    @JsonValue
    public String wireValue() {
      return wireValue;
    }

    @JsonCreator
    public static JobPhase fromWireValue(String value) {
      return ScenarioWireValue.parse(JobPhase.class, value);
    }
  }

  /**
   * An asynchronous continuation's job, run by a `timerFire`: its side, an `asyncAfter` job's flow and its due time. A
   * `before`, `instance` or `instanceAfter` job has no flow, as CIB keeps none for it (`MessageJobDeclaration.java:74-81`;
   * the inner activity of a Multi-Instance body leaves by no transition of its own), nor has a `delivery` job, which
   * hands an asynchronously thrown Signal to its catch (CIB-EXT-0073).
   */
  public record JobDetail(JobPhase phase, String flow, long dueMs) implements WaitDetail {
    public JobDetail {
      requireJob(phase, flow, dueMs);
    }

    @Override
    public InputKind input() {
      return InputKind.TIMER_FIRE;
    }

    @Override
    public String kindName() {
      return "job";
    }
  }

  @JsonTypeInfo(use = JsonTypeInfo.Id.NAME, property = "kind")
  @JsonSubTypes({
    @JsonSubTypes.Type(value = SemanticOutcome.class, name = "semantic"),
    @JsonSubTypes.Type(value = HarnessFailure.class, name = "harnessFailure"),
    @JsonSubTypes.Type(value = InfrastructureFailure.class, name = "infrastructureFailure")
  })
  public sealed interface ScenarioOutcome
      permits SemanticOutcome, HarnessFailure, InfrastructureFailure {}

  public record SemanticOutcome(CommandOutcome outcome) implements ScenarioOutcome {
    public SemanticOutcome {
      Objects.requireNonNull(outcome, "outcome");
    }
  }

  public record HarnessFailure() implements ScenarioOutcome {}

  public record InfrastructureFailure() implements ScenarioOutcome {}

  public record CanonicalResult(ScenarioOutcome outcome, List<CanonicalObservation> trace) {
    public CanonicalResult {
      Objects.requireNonNull(outcome, "outcome");
      trace = List.copyOf(trace);
    }
  }

  /**
   * The answer for a scenario the runner could not run, a harness failure distinct from every semantic outcome: the
   * runner names it and goes on with the next scenario, because each run deletes its deployment and resets the clock.
   */
  public record ScenarioHarnessFailure(String kind, String scenarioId, String failure) {
    public ScenarioHarnessFailure {
      Objects.requireNonNull(kind, "kind");
      Objects.requireNonNull(scenarioId, "scenarioId");
      Objects.requireNonNull(failure, "failure");
    }
  }

  /** Diagnostics are optional because a harness or infrastructure failure may precede collection. */
  public record ScenarioResult(
      String kind,
      String scenarioId,
      ScenarioOutcome outcome,
      List<CanonicalObservation> trace,
      ScenarioDiagnosticsProtocol.Diagnostics diagnostics) {
    public ScenarioResult {
      Objects.requireNonNull(kind, "kind");
      Objects.requireNonNull(scenarioId, "scenarioId");
      Objects.requireNonNull(outcome, "outcome");
      trace = List.copyOf(trace);
    }
  }
}
