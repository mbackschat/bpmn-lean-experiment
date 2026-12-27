package org.bpmnlean.cibseven;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import org.cibseven.bpm.impl.juel.BooleanOperations;
import org.cibseven.bpm.impl.juel.NumberOperations;
import org.cibseven.bpm.impl.juel.TypeConverter;
import org.cibseven.bpm.impl.juel.jakarta.el.ELException;
import org.junit.Test;

/**
 * What the pinned JUEL computes with a {@code Double} on the JVM the profile declares: each answer of the double table
 * is computed here from the questions alone and only then compared with the retained one, to which the kernels are held.
 * A double is the unsigned decimal number of its bits, every NaN the one pattern of {@link Double#doubleToLongBits}.
 */
public final class CibSevenDoubleTableTest {

  private static final TypeConverter CONVERTER = TypeConverter.DEFAULT;

  @Test
  public void runsOnTheJavaVersionTheProfileDeclares() throws Exception {
    var profile = new ObjectMapper().readTree(Path.of("../../profiles/cibseven-2.2.0/profile.json").toFile());
    assertEquals(
        profile.get("environment").get("java").asText(),
        String.valueOf(Runtime.version().feature()));
  }

  @Test
  public void computesEveryRetainedAnswer() throws Exception {
    var retained = table("answers");
    var differences = new ArrayList<String>();
    var asked = 0;
    for (var group : table("questions").properties()) {
      var expected = retained.path(group.getKey());
      assertEquals(group.getKey(), group.getValue().size(), expected.size());
      for (var index = 0; index < expected.size(); index += 1) {
        asked += 1;
        var question = group.getValue().get(index);
        var computed = answer(question);
        var answer = expected.get(index).isNull() ? null : expected.get(index).asText();
        if (!Objects.equals(computed, answer)) differences.add(question + ": JVM " + computed + ", retained " + answer);
      }
    }
    assertTrue("the table asks nothing", asked > 0);
    assertEquals(String.join("\n", differences), 0, differences.size());
  }

  private static JsonNode table(String name) throws Exception {
    return new ObjectMapper()
        .readTree(CibSevenDoubleTableTest.class.getResource("double-table/" + name + ".json"));
  }

  private static String answer(JsonNode question) {
    var operands = new ArrayList<String>();
    for (var index = 1; index < question.size(); index += 1) operands.add(question.get(index).asText());
    return switch (question.get(0).asText()) {
      case "add" -> bits(NumberOperations.add(CONVERTER, left(operands), right(operands)));
      case "subtract" -> bits(NumberOperations.sub(CONVERTER, left(operands), right(operands)));
      case "multiply" -> bits(NumberOperations.mul(CONVERTER, left(operands), right(operands)));
      case "divide" -> bits(NumberOperations.div(CONVERTER, left(operands), right(operands)));
      case "remainder" -> bits(NumberOperations.mod(CONVERTER, left(operands), right(operands)));
      case "negate" -> bits(NumberOperations.neg(CONVERTER, left(operands)));
      case "order" -> order(left(operands), right(operands));
      case "read" -> read(operands.get(0));
      case "write" -> CONVERTER.convert(left(operands), String.class);
      case "ofDecimal" -> bits(CONVERTER.convert(
          new BigDecimal(new BigInteger(operands.get(0)), Integer.parseInt(operands.get(1))), Double.class));
      case "toDecimal" -> exact(left(operands));
      default -> throw new IllegalArgumentException("unknown operation in " + question);
    };
  }

  private static Double left(List<String> operands) {
    return Double.longBitsToDouble(Long.parseUnsignedLong(operands.get(0)));
  }

  private static Double right(List<String> operands) {
    return Double.longBitsToDouble(Long.parseUnsignedLong(operands.get(1)));
  }

  private static String bits(Number result) {
    return Long.toUnsignedString(Double.doubleToLongBits((Double) result));
  }

  /** JUEL's {@code <} and {@code >}, both false for equal operands and beside a NaN, which {@code ==} tells apart. */
  private static String order(Double left, Double right) {
    if (BooleanOperations.lt(CONVERTER, left, right)) return "less";
    if (BooleanOperations.gt(CONVERTER, left, right)) return "greater";
    return left.doubleValue() == right.doubleValue() ? "equal" : "unordered";
  }

  private static String read(String text) {
    try {
      return bits(CONVERTER.convert(text, Double.class));
    } catch (ELException refused) {
      return null;
    }
  }

  private static String exact(Double value) {
    try {
      var decimal = CONVERTER.convert(value, BigDecimal.class);
      return decimal.unscaledValue() + " " + decimal.scale();
    } catch (NumberFormatException refused) {
      return null;
    }
  }
}
