import { request } from "node:http";
import { setTimeout as delay } from "node:timers/promises";

export async function waitForPagesServer(url) {
  for (let attempt = 0; attempt < 50; attempt++) {
    // Node 24's fetch can assert when the Python HTTP/1.0 server closes the connection.
    const ready = await new Promise(resolve => {
      const probe = request(url, { method: "HEAD", signal: AbortSignal.timeout(1000) }, response => {
        response.on("error", () => resolve(false));
        response.on("end", () => resolve(response.statusCode === 200));
        response.resume();
      });
      probe.on("error", () => resolve(false));
      probe.end();
    });
    if (ready) return;
    await delay(100);
  }
  throw new Error(`Pages test server did not start at ${url}`);
}
