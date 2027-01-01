import { readFileSync } from "node:fs";

import { PlatformConfigurationError } from "./configuration-error.js";

/** How the gateway writes a person's groups into one header: as a JSON list, or with one of three separators between them. */
export const GatewayGroupsFormat = Object.freeze({
  Json: "json",
  Comma: ",",
  Semicolon: ";",
  Bar: "|",
} as const);

export type GatewayGroupsFormat = typeof GatewayGroupsFormat[keyof typeof GatewayGroupsFormat];

/** The gateway is the web server in front of this one, with the customer's own sign-in, that says by headers who sends a request. */
export type GatewaySettings = Readonly<{
  /** One, or two while the gateway changes from one to the other. Whoever knows one of them is believed any name. */
  secrets: readonly string[];
  groupsFormat: GatewayGroupsFormat;
  personHeader: string;
  groupsHeader: string;
  /** Where a person ends the own sign-in, `null` where the gateway has no such address. */
  signOutUrl: string | null;
}>;

/** The one header whose name cannot be changed. */
export const gatewaySecretHeader = "Bpmn-Gateway-Secret";

const defaultPersonHeader = "Bpmn-Gateway-Person";
const defaultGroupsHeader = "Bpmn-Gateway-Groups";

/** Every setting of a gateway; all of them are refused where there is none. */
export const gatewaySettingNames = [
  "PLATFORM_GATEWAY_SECRET_FILE",
  "PLATFORM_GATEWAY_GROUPS_FORMAT",
  "PLATFORM_GATEWAY_PERSON_HEADER",
  "PLATFORM_GATEWAY_GROUPS_HEADER",
  "PLATFORM_GATEWAY_SIGN_OUT_URL",
] as const;

export function readGatewaySettings(environment: NodeJS.ProcessEnv): GatewaySettings {
  return snapshotGatewaySettings({
    secrets: readSecrets(required(environment, "PLATFORM_GATEWAY_SECRET_FILE")),
    groupsFormat: required(environment, "PLATFORM_GATEWAY_GROUPS_FORMAT") as GatewayGroupsFormat,
    personHeader: environment.PLATFORM_GATEWAY_PERSON_HEADER ?? defaultPersonHeader,
    groupsHeader: environment.PLATFORM_GATEWAY_GROUPS_HEADER ?? defaultGroupsHeader,
    signOutUrl: environment.PLATFORM_GATEWAY_SIGN_OUT_URL ?? null,
  });
}

/** A checked copy of `settings`. */
export function snapshotGatewaySettings(settings: GatewaySettings): GatewaySettings {
  const secrets = [...settings.secrets];
  if (secrets.length < 1 || secrets.length > 2 || secrets.some((secret) => !/^[!-~]{32,}$/u.test(secret))) {
    throw new PlatformConfigurationError("PLATFORM_GATEWAY_SECRET_FILE must hold one or two lines, each of at least 32 visible ASCII characters without a space");
  }
  if (!Object.values(GatewayGroupsFormat).includes(settings.groupsFormat)) {
    throw new PlatformConfigurationError("PLATFORM_GATEWAY_GROUPS_FORMAT must be json or one of the separators , ; |");
  }
  requireHeaderName(settings.personHeader, "PLATFORM_GATEWAY_PERSON_HEADER");
  requireHeaderName(settings.groupsHeader, "PLATFORM_GATEWAY_GROUPS_HEADER");
  if (settings.personHeader.toLowerCase() === settings.groupsHeader.toLowerCase()) {
    throw new PlatformConfigurationError("PLATFORM_GATEWAY_GROUPS_HEADER must name another header than PLATFORM_GATEWAY_PERSON_HEADER");
  }
  if (settings.signOutUrl !== null && !isSignOutUrl(settings.signOutUrl)) {
    throw new PlatformConfigurationError("PLATFORM_GATEWAY_SIGN_OUT_URL must be an address with http or https, or a path that begins with one slash");
  }
  return Object.freeze({ ...settings, secrets: Object.freeze(secrets) });
}

/** The lines of the secret's file, whose last one may end or not. */
function readSecrets(file: string): readonly string[] {
  let content: string;
  try {
    content = readFileSync(file, "latin1");
  } catch {
    throw new PlatformConfigurationError("PLATFORM_GATEWAY_SECRET_FILE must name a file that the server can read");
  }
  return content.replace(/\r?\n$/u, "").split(/\r?\n/u);
}

/** Names that mean something else in a request, so that no gateway can give them a second meaning. */
const takenHeaders: ReadonlySet<string> = new Set([
  gatewaySecretHeader.toLowerCase(), "authorization", "bpmn-page-person", "connection", "content-length", "content-type", "cookie", "host", "origin", "transfer-encoding",
]);

function requireHeaderName(name: string, setting: string): void {
  if (!/^[!#$%&'*+.^_`|~0-9A-Za-z-]+$/u.test(name)) throw new PlatformConfigurationError(`${setting} must be the name of an HTTP header`);
  if (takenHeaders.has(name.toLowerCase())) throw new PlatformConfigurationError(`${setting} must name a header without a meaning of its own`);
}

/** A path with two slashes, or with a backslash behind the first, names another host to a browser. */
function isSignOutUrl(value: string): boolean {
  if (!/^[!-~]+$/u.test(value)) return false;
  if (value.startsWith("/")) return !/^\/[/\\]/u.test(value);
  const url = URL.parse(value);
  return url !== null && /^https?:\/\//iu.test(value) && url.username === "" && url.password === "";
}

function required(environment: NodeJS.ProcessEnv, name: string): string {
  const value = environment[name];
  if (value === undefined || value.trim().length === 0) throw new PlatformConfigurationError(`${name} is required with PLATFORM_IDENTITY gateway`);
  return value;
}
