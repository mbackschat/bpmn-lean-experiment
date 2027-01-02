/** Is ended as by an operating system short of memory. */
process.on("message", () => { process.kill(process.pid, "SIGKILL"); });
