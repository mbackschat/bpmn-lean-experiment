/** A setting the server cannot start with. Its message is shown to the operator as it is, so it names the setting and never quotes its value. */
export class PlatformConfigurationError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "PlatformConfigurationError";
  }
}
