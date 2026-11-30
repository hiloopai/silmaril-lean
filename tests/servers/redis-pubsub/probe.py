#!/usr/bin/env python3
"""Exercise the direct-channel profile against a disposable pinned Redis server."""

import argparse
import socket
from contextlib import ExitStack


class Client:
    def __init__(self, host, port, stack):
        self.socket = stack.enter_context(socket.create_connection((host, port), timeout=3))
        self.reader = stack.enter_context(self.socket.makefile("rb"))

    def send(self, *argv):
        self.socket.sendall(
            b"*%d\r\n" % len(argv)
            + b"".join(b"$%d\r\n" % len(arg) + arg + b"\r\n" for arg in argv)
        )

    def read(self):
        line = self.reader.readline()
        if not line.endswith(b"\r\n"):
            raise ValueError(f"incomplete frame header {line!r}")
        tag, value = line[:1], line[1:-2]
        if tag == b"$":
            size = int(value)
            if size == -1:
                return (tag, None)
            raw = self.reader.read(size + 2)
            if len(raw) != size + 2 or not raw.endswith(b"\r\n"):
                raise ValueError(f"incomplete bulk string of length {size}")
            return raw[:-2]
        if tag == b"_":
            return (tag, None)
        if tag == b":":
            return int(value)
        if tag in (b"*", b">", b"%"):
            size = int(value) * (2 if tag == b"%" else 1)
            return (tag, [self.read() for _ in range(size)])
        if tag in (b"+", b"-"):
            return (tag, value)
        raise ValueError(f"unexpected frame header {line!r}")

    def command(self, *argv):
        self.send(*argv)
        return self.read()

    def expect(self, expected):
        expect(self.read(), expected)


def expect(actual, expected):
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


def frame(tag, kind, channel, value):
    return (tag, [kind, channel, value])


def probe(host, port):
    with ExitStack() as stack:
        publisher, resp2, resp3, outsider = [Client(host, port, stack) for _ in range(4)]
        info = publisher.command(b"INFO", b"server").splitlines()
        if b"redis_version:8.12.0" not in info or b"redis_mode:standalone" not in info:
            raise AssertionError("expected standalone Redis OSS 8.12.0")
        expect(resp3.command(b"HELLO", b"3")[0], b"%")

        channel, other, missing = b"room\x00\xff", b"", b"room\x00\xfe"
        first, second = b"payload\x00\xff", b""
        for client, db, value in ((publisher, b"1", b"one"), (resp2, b"2", b"two"),
                                  (resp3, b"3", b"three"), (outsider, b"4", b"four")):
            expect(client.command(b"SELECT", db), (b"+", b"OK"))
            expect(client.command(b"SET", channel, value), (b"+", b"OK"))

        expect(resp2.command(b"UNSUBSCRIBE"), frame(b"*", b"unsubscribe", (b"$", None), 0))
        expect(resp3.command(b"UNSUBSCRIBE"), frame(b">", b"unsubscribe", (b"_", None), 0))
        resp2.send(b"SUBSCRIBE", channel, channel, other)
        for name, count in ((channel, 1), (channel, 1), (other, 2)):
            resp2.expect(frame(b"*", b"subscribe", name, count))
        expect(resp3.command(b"SUBSCRIBE", channel), frame(b">", b"subscribe", channel, 1))
        expect(outsider.command(b"SUBSCRIBE", missing), frame(b"*", b"subscribe", missing, 1))

        tag, error = resp2.command(b"PUBLISH", channel, b"rejected")
        expect(tag, b"-")
        if b"only (P|S)SUBSCRIBE" not in error:
            raise AssertionError(f"expected subscribed RESP2 dispatch error, got {error!r}")
        expect(resp3.command(b"GET", channel), b"three")

        expect(publisher.command(b"PUBLISH", channel, first), 2)
        resp3.expect(frame(b">", b"message", channel, first))
        expect(resp3.command(b"PUBLISH", channel, second), 2)
        resp2.expect(frame(b"*", b"message", channel, first))
        resp2.expect(frame(b"*", b"message", channel, second))
        resp3.expect(frame(b">", b"message", channel, second))
        expect(publisher.command(b"PUBLISH", other, second), 1)
        resp2.expect(frame(b"*", b"message", other, second))
        outsider.send(b"UNSUBSCRIBE", missing)
        outsider.expect(frame(b"*", b"unsubscribe", missing, 0))

        resp2.send(b"UNSUBSCRIBE", missing, other, other, channel)
        for name, count in ((missing, 2), (other, 1), (other, 1), (channel, 0)):
            resp2.expect(frame(b"*", b"unsubscribe", name, count))
        expect(resp2.command(b"GET", channel), b"two")
        expect(resp2.command(b"PUBLISH", channel, second), 1)
        resp3.expect(frame(b">", b"message", channel, second))
        expect(resp2.command(b"PING"), (b"+", b"PONG"))

        for tag, client in ((b"*", resp2), (b">", resp3)):
            client.send(b"SUBSCRIBE", channel, other, missing)
            for name, count in ((channel, 1), (other, 2), (missing, 3)):
                client.expect(frame(tag, b"subscribe", name, count))
            client.send(b"UNSUBSCRIBE")
            removed = set()
            for count in (2, 1, 0):
                reply_tag, (kind, name, size) = client.read()
                expect((reply_tag, kind, size), (tag, b"unsubscribe", count))
                removed.add(name)
            expect(removed, {channel, other, missing})

        expect(publisher.command(b"PUBLISH", channel, first), 0)
        expect(resp2.command(b"PING"), (b"+", b"PONG"))
        expect(resp3.command(b"PING"), (b"+", b"PONG"))
        expect(publisher.command(b"GET", channel), b"one")
        expect(outsider.command(b"GET", channel), b"four")
    print("Redis 8.12.0 direct-channel probe passed (four clients, four DBs, RESP2 and RESP3).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=16387)
    args = parser.parse_args()
    probe(args.host, args.port)
