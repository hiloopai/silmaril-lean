#!/usr/bin/env python3
"""Replay the C1 wire samples against the pinned Redis image on a local Unix socket."""

import json
import os
from pathlib import Path
import select
import socket
import subprocess
import tempfile
import time


EVIDENCE_DIR = Path(__file__).resolve().parents[3] / "docs/projects/redis-c1"


def connect(path):
    connection = socket.socket(socket.AF_UNIX)
    connection.settimeout(3)
    try:
        connection.connect(str(path))
    except OSError:
        connection.close()
        raise
    return connection


def wait_ready(path):
    deadline = time.monotonic() + 10
    while True:
        try:
            with connect(path):
                return
        except (FileNotFoundError, ConnectionRefusedError):
            if time.monotonic() >= deadline:
                raise
            time.sleep(0.05)


def run_case(path, name, steps):
    replies = []
    with connect(path) as connection:
        for step in steps:
            connection.sendall(step["send"].encode("latin-1"))
            expected = step["expect"].encode("latin-1")
            if not expected and select.select([connection], [], [], 0.2)[0]:
                raise AssertionError(f"{name}: socket became readable before receiving LF")
            reply = bytearray()
            while len(reply) < len(expected):
                data = connection.recv(len(expected) - len(reply))
                if not data:
                    break
                reply.extend(data)
            if reply != expected:
                raise AssertionError(f"{name}: got {bytes(reply)!r}, expected {expected!r}")
            replies.append(reply.hex())
    return replies


def main():
    evidence = json.loads((EVIDENCE_DIR / "wire-evidence.json").read_text())
    reference = json.loads((EVIDENCE_DIR / evidence["reference"]).read_text())
    runtime = reference["runtime"]

    with tempfile.TemporaryDirectory(prefix="redis-inline-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--detach", "--rm", "--network", "host",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--platform", runtime["platform"], "--mount", f"type=bind,src={directory},dst=/probe",
            "--entrypoint", "redis-server", runtime["image"], "--port", "0",
            "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            path = Path(directory) / "redis.sock"
            wait_ready(path)
            results = {name: run_case(path, name, steps)
                       for name, steps in evidence["probe"]["cases"].items()}
        finally:
            subprocess.run(["docker", "stop", "--time", "1", container],
                           stdout=subprocess.DEVNULL, check=True)
    print(json.dumps({"release": reference["release"], "runtime": runtime["image"],
                      "reply_hex": results}, indent=2))


if __name__ == "__main__":
    main()
