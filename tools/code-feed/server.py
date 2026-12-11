"""Local, read-only feed of Lean declarations from the startup Git revision."""
import argparse
from collections import defaultdict
from functools import lru_cache
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import random
import re
import subprocess

HERE = Path(__file__).resolve().parent
DECL = re.compile(
    r"^(?:@\[.*?\]\s+)?(?:(?:public|private|protected|partial|noncomputable|unsafe)\s+)*"
    r"(def|abbrev|structure|inductive|class|theorem|lemma)\s+([^\s:({\[]+)"
)
SKIP = re.compile(r"/(?:Raw|Vendor|Generated[^/]*|Fixtures?|Corpus|Secrets?|Credentials)(?:/|\.)", re.I)


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=HERE.parents[1])


def catalog(rev):
    files = {}
    for record in git("ls-tree", "-rlz", rev, "Silmaril", "tools").decode().split("\0"):
        if not record:
            continue
        info, path = record.split("\t", 1)
        mode, _, oid, size = info.split()
        if (mode == "100644" and path.endswith(".lean") and not SKIP.search(path)
                and 100 <= int(size) <= 131072):
            files.setdefault(oid, path)
    return files


@lru_cache(4)
def order(seed):
    rng = random.Random(seed)
    groups = defaultdict(list)
    for oid, path in files.items():
        parts = path.split("/")
        region = parts[1] if parts[0] == "Silmaril" else "tools"
        groups[region].append(oid)
    for group in groups.values():
        rng.shuffle(group)
    active = list(groups.values())
    result = []
    while active:
        rng.shuffle(active)
        result.extend(group.pop() for group in active)
        active = [group for group in active if group]
    return result


@lru_cache(64)
def read(oid):
    if oid not in files:
        return None
    try:
        source = git("cat-file", "blob", oid).decode()
    except UnicodeDecodeError:
        return None
    if ("\0" in source or re.search(r"generated|do not edit", source[:600], re.I)
            or re.search(r"-----BEGIN .*PRIVATE KEY-----|gh[pousr]_[\w]{30}|AKIA[A-Z0-9]{16}", source)):
        return None
    lines = source.removesuffix("\n").split("\n")
    if len(lines) > 3000 or max(map(len, lines)) > 400:
        return None
    candidates = []
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        end = i + 1
        while end < min(i + 10, len(lines)) and lines[end].startswith((" ", "\t", "|")):
            end += 1
        if end - i >= 3:
            candidates.append((i, end, m))
    if not candidates:
        return None
    i, end, match = random.Random(oid).choice(candidates)
    return dict(id=oid, path=files[oid], start=i+1, kind=match[1], name=match[2],
                lines=lines[i:end]), lines


class Handler(BaseHTTPRequestHandler):
    def reply(self, value, mime="application/json"):
        data = value if isinstance(value, bytes) else json.dumps(value).encode()
        self.send_response(200)
        self.send_header("Content-Type", mime + "; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Security-Policy", "default-src 'self'; object-src 'none'; base-uri 'none'")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        host = self.headers.get("Host", "").split(":")[0]
        if host not in ("localhost", "127.0.0.1", args.preview_host):
            return self.send_error(403)
        assets = {"/": ("index.html", "text/html"), "/app.js": ("app.js", "text/javascript"),
                  "/style.css": ("style.css", "text/css")}
        if self.path in assets:
            name, mime = assets[self.path]
            return self.reply((HERE / name).read_bytes(), mime)
        m = re.fullmatch(r"/feed/(\d{1,10})/(\d{1,9})", self.path)
        if m:
            ids = order(int(m[1]))
            cursor = int(m[2])
            items = []
            for oid in ids[cursor:cursor+60]:
                cursor += 1
                entry = read(oid)
                if entry:
                    items.append(entry[0])
                    if len(items) == 10:
                        break
            return self.reply(dict(items=items, next=cursor if cursor < len(ids) else None,
                                   revision=revision[:8]))
        m = re.fullmatch(r"/(source|item)/([a-f0-9]{40})", self.path)
        if m and (entry := read(m[2])):
            return self.reply(entry[1] if m[1] == "source" else entry[0])
        self.send_error(404)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--port", type=int, default=5173)
    parser.add_argument("--preview-host", help="Allow this exact private proxy hostname")
    args = parser.parse_args()
    revision = git("rev-parse", "HEAD").decode().strip()
    files = catalog(revision)
    server = ThreadingHTTPServer(("0.0.0.0" if args.preview_host else "127.0.0.1", args.port), Handler)
    print(f"http://localhost:{server.server_port} · {revision[:8]}", flush=True)
    server.serve_forever()
