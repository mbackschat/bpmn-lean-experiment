/**
 * Verifies the Java 21 trust boundary independently of one host's installation layout.
 *
 * Explicit configuration must fail closed, while every selected home must contain bin/java and report Java major version 21.
 */

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { resolveJavaHome, sdkmanrcJava } from "./java-home.ts";

const validHomes = new Set([
  "/approved/bpmn-java",
  "/approved/java",
  "/usr/lib/jvm/java-21-openjdk-amd64",
  "/sdkman/candidates/java/21.0.13.1+2-tem",
  "/sdkman/candidates/java/25.0.5.1+2-tem",
].map((home) => `${home}/bin/java`));
const exists = (candidate: string): boolean => validHomes.has(candidate);
const javaMajorVersion = (home: string): number =>
  home === "/wrong/java" || home.includes("/25.") ? 25 : 21;

test("prefers explicit BPMN Java configuration", () => {
  assert.equal(
    resolveJavaHome({
      environment: {
        BPMN_JAVA_HOME: "/approved/bpmn-java",
        JAVA_HOME: "/approved/java",
      },
      platform: "linux",
      exists,
      javaMajorVersion,
    }),
    "/approved/bpmn-java",
  );
});

test("rejects invalid explicit configuration instead of falling back", () => {
  assert.throws(
    () =>
      resolveJavaHome({
        environment: { BPMN_JAVA_HOME: "/missing/java" },
        platform: "linux",
        exists,
        javaMajorVersion,
      }),
    /BPMN_JAVA_HOME does not contain bin\/java/,
  );
});

test("rejects an explicit Java home with the wrong major version", () => {
  assert.throws(
    () =>
      resolveJavaHome({
        environment: { BPMN_JAVA_HOME: "/wrong/java" },
        platform: "linux",
        exists: () => true,
        javaMajorVersion,
      }),
    /must identify Java 21, found 25/,
  );
});

test("uses a valid platform default when configuration is absent", () => {
  assert.equal(
    resolveJavaHome({
      environment: {},
      platform: "linux",
      exists,
      javaMajorVersion,
      resolvePathJava: () => undefined,
    }),
    "/usr/lib/jvm/java-21-openjdk-amd64",
  );
});

test("prefers the installed .sdkmanrc pin over a Java 21 JAVA_HOME", () => {
  assert.equal(
    resolveJavaHome({
      environment: { JAVA_HOME: "/approved/java" },
      platform: "darwin",
      exists,
      javaMajorVersion,
      sdkmanJavaHome: () => "/sdkman/candidates/java/21.0.13.1+2-tem",
      resolveMacJavaHome: () => undefined,
    }),
    "/sdkman/candidates/java/21.0.13.1+2-tem",
  );
});

test("keeps BPMN_JAVA_HOME above the .sdkmanrc pin", () => {
  assert.equal(
    resolveJavaHome({
      environment: { BPMN_JAVA_HOME: "/approved/bpmn-java" },
      platform: "darwin",
      exists,
      javaMajorVersion,
      sdkmanJavaHome: () => "/sdkman/candidates/java/21.0.13.1+2-tem",
    }),
    "/approved/bpmn-java",
  );
});

test("rejects an installed .sdkmanrc pin that is not Java 21 instead of falling back", () => {
  assert.throws(
    () =>
      resolveJavaHome({
        environment: { JAVA_HOME: "/approved/java" },
        platform: "darwin",
        exists,
        javaMajorVersion,
        sdkmanJavaHome: () => "/sdkman/candidates/java/25.0.5.1+2-tem",
      }),
    /\.sdkmanrc must identify Java 21, found 25/,
  );
});

test("falls through when the .sdkmanrc pin is not installed, and names the install command when nothing is found", () => {
  assert.equal(
    resolveJavaHome({
      environment: { JAVA_HOME: "/approved/java" },
      platform: "darwin",
      exists,
      javaMajorVersion,
      sdkmanJavaHome: () => "/sdkman/candidates/java/21.0.99-tem",
      resolveMacJavaHome: () => undefined,
    }),
    "/approved/java",
  );
  assert.throws(
    () =>
      resolveJavaHome({
        environment: {},
        platform: "darwin",
        exists,
        javaMajorVersion,
        sdkmanJavaHome: () => "/sdkman/candidates/java/21.0.99-tem",
        resolveMacJavaHome: () => undefined,
        resolvePathJava: () => undefined,
      }),
    /sdk env install/,
  );
});

test("reads the java pin of an .sdkmanrc and ignores comments", () => {
  assert.equal(sdkmanrcJava("# Temurin\njava=21.0.13.1+2-tem\n"), "21.0.13.1+2-tem");
  assert.equal(sdkmanrcJava("# none\nmaven=3.9.9\n"), undefined);
});

test("the repository's .sdkmanrc pins the Java major version and distribution every hosted setup-java step uses", () => {
  const pin = sdkmanrcJava(readFileSync(new URL("../.sdkmanrc", import.meta.url), "utf8"));
  assert.match(pin ?? "", /^21\.[\d.+]+-tem$/u);
  const workflow = readFileSync(new URL("../.github/workflows/verify.yml", import.meta.url), "utf8");
  const steps = [...workflow.matchAll(/distribution: (\S+)\n\s+java-version: "(\d+)"/gu)];
  assert.ok(steps.length > 0, "verify.yml sets up Java");
  for (const [, distribution, major] of steps) assert.deepEqual([distribution, major], ["temurin", "21"]);
});
