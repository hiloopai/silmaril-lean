"""Compare Neel Krishnaswami's guarded SC semantics with the versioned port."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

BASE = "e274cab7fdcc7258dbd1e2fc2fb546ba56e51269"
PRE = "9861e44c2b473c1107046546ba729d2a77bc1f43"
GUARD = "5f8fd95005f04ba6983abaffe609391fd9468fa3"
RO = "99f14096e27c6fdcb3898e42d8e423a952f399f2"
NOTE = "25ea548207a0332595ca5f20451eb4aef9db2073"
PINS = (PRE, GUARD, RO, NOTE)
DOC = Path("docs/ssa/ssa-v2")
MAP = DOC / "started-total-names.tsv"
DELTA = DOC / "delta-started-total.tsv"
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
TOPIC = "SSA/KrishnaswamiStartedTotal"
COMPILED = "c1c79b11e9fef9ec08398acdcde6e33536fb14bef1a1c83c93018fa56a3bc16a"
SCRIPTS = "77047f79e7edf76b6040c524b66acf080d9530d0a32390c5af5f7999b4d4f451"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(value):
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", repo, *args],
        env=dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1"),
    )


def blob(repo, pin, path):
    return git(repo, "cat-file", "blob", f"{pin}:{path}")


def manifest(repo, rows):
    paths = {r["source_path"] for r in rows}
    for old, new in zip((BASE, *PINS), PINS):
        commit = git(repo, "cat-file", "commit", new).split(b"\n\n", 1)[0]
        if re.findall(rb"^parent (\w+)$", commit, re.M) != [old.encode()]:
            raise ValueError(f"Unexpected parent at {new}")
        if new != PRE:
            paths.update(git(repo, "diff", "--name-only", old, new).decode().splitlines())
    names = ["source_path", *("sha256_at_" + p[:8] for p in PINS)]
    yield "\t".join(names)
    for f in sorted(paths):
        yield "\t".join([f, *(digest(blob(repo, p, f)) for p in PINS)])


def check_inputs(repo, pin, directory, rows):
    pending = [r["source_path"] for r in rows]
    pending.extend(["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"])
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        data = blob(repo, pin, path)
        if (directory / path.removeprefix("lean/")).read_bytes() != data:
            raise ValueError(f"Changed build input {path} at {pin}")
        for name in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            pending.append("lean/" + name.replace(".", "/") + ".lean")
    print(f"Verified {len(seen)} author inputs at {pin[:8]}.")


def blocks(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"^\s*--.*", "", text, flags=re.M)
    chunks = re.split(r"\n(?=(?!termination_by\b)\S)", text)
    found = {}
    for chunk in chunks:
        m = re.match(r"(?:private )?(?:def|structure|theorem) (\S+)", chunk)
        if m:
            name = m[1]
            if name in found:
                raise ValueError(f"Duplicate block {name}")
            found[name] = "\n".join(line.rstrip() for line in chunk.splitlines() if line.strip())
    return found


def restore(text, path):
    """Undo spelling, field-notation and equation-lemma adaptations."""
    text = re.sub(r"\bproof_", "", text)
    text = re.sub(r"\b(SafeDTot|SafeDTF|safeDTF_\w+|safeDTot_op)Rev\b", r"\1", text)
    text = text.replace("Vf103e7f4.SC.Pool.HasStart.of_join h hj", "h.of_join hj")
    if "/Thread/" in path:
        text = text.replace("SSA.Pool.Env", "Env")
        text = text.replace("SSA.SC.Pool.LeRet.frame_runs hW hsem hle", "hle.frame_runs hW hsem")
        text = text.replace("SSA.SC.Pool.Step.safeDTF_tok h ", "h.safeDTF_tok ")
        text = text.replace("SSA.SC.Pool.sound_all", "sound_all")
        text = text.replace("SSA.SC.Pool.DivAt.more", "DivAt.more")
        text = text.replace("delta Machine.frameStop\n    simp", "simp [Machine.frameStop]")
        return text.replace("delta TotClBelow\n  simp only [exists_prop]",
                            "simp only [exists_prop, TotClBelow]")
    text = text.replace("Specified.Ref.SafeRel.Op (scTotCl T) Sg.lift", "(scTotCl T).Op Sg.lift")
    text = re.sub(r"\b(?:Designated|Specified)\.Ref\.", "", text)
    text = text.replace("SSA.NoLockset", "NoLockset").replace("V4b3f8f5b.SC.CEffRegR", "CEffRegR")
    text = text.replace("_root_.SSA.V5f8fd950.SC.", "_root_.SSA.SC.")
    text = text.replace("V5f8fd950.SC.SafePTCl", "SafePTCl")
    text = text.replace("V5f8fd950.SC.Pool.", "Pool.").replace("SSA.SC.Pool.", "Pool.")
    if not path.endswith("TotClEnd.lean"):
        text = re.sub(r"(?<![.\w])Pool\.", "SC.Pool.", text)
    return text


def scripts(rows, repo):
    result = {}
    groups = sorted({(r["revision"], r["source_path"]) for r in rows})
    for rev, path in groups:
        stem = Path(path.removeprefix("lean/SSA/SC/"))
        ns = "SC.Pool" if stem.parts[0] == "Thread" else "Ref"
        parts = [Path("Silmaril/Proofs", TOPIC, stem),
                 Path("Silmaril", TOPIC, stem.with_suffix(""), "Defs.lean")]
        original = blocks(blob(repo, GUARD if rev == GUARD[:8] else RO, path).decode()) if repo else {}
        for part in parts:
            if not part.exists():
                continue
            text = part.read_text(encoding="utf-8").split(f"namespace SSA.V{rev}.{ns}\n")[1]
            text = text.split(f"end SSA.V{rev}.{ns}")[0]
            for name, block in blocks(restore(text, path)).items():
                key = f"{rev}/{path}/{name}"
                if key in result or (repo and block != original.get(name)):
                    raise ValueError(f"Duplicate or modified source block {key}")
                result[key] = block
    if len(result) != 100:
        raise ValueError("Expected 98 public declarations and two private helpers")
    return result


def export(cwd, mode, toolchain=None):
    env = dict(os.environ)
    if toolchain:
        env["PATH"] = str(toolchain.resolve()) + os.pathsep + env["PATH"]
    output = subprocess.check_output(
        ["lake", "env", "lean", "-R", AUDIT.parent, "-DautoImplicit=false", "-DwarningAsError=true",
         "--run", AUDIT, mode, MAP.resolve()], cwd=cwd, env=env,
    )
    rows = [json.loads(line) for line in output.splitlines()]
    return {r[0]: r[1:] for r in rows}


def compare(author, port, rows):
    # Map source names forward. Never identify the two TotCl relations in the port.
    names = {r["source_name"]: r["public_name"] for r in rows if r["revision"] == GUARD[:8]}
    names.update({
        "SSA.Sig.Des": "SSA.Sig.BaseDes",
        "SSA.Machine.SafeDTF": "SSA.Machine.SafeDTFRev",
        "SSA.Machine.SafeDTot": "SSA.Machine.SafeDTotRev",
        "SSA.SC.CEffRegR": "SSA.V4b3f8f5b.SC.CEffRegR",
        "SSA.SC.ValidP": "SSA.Designated.SC.ValidP",
        "SSA.Ref.SafeRel.Op": "SSA.Specified.Ref.SafeRel.Op",
        "SSA.Ref.Safety": "SSA.Specified.Ref.Safety",
        "SSA.Ref.scRunsSafetyPart": "SSA.Specified.Ref.scRunsSafetyPart",
        "Union.union": "Max.max", "Finset.instUnion": "Finset.instMax",
    })
    for n in ("Assn CAssn CTm FmlIn Interpretation LTyR Model PostL SafeRel Spec Specs ThrModel "
              "exitPostT obsA postPT scRuns scTot stPart").split():
        names["SSA.Ref." + n] = "SSA.Designated.Ref." + n
    for n in ("Cfg DivAt Env Fits FitsAt HasStart Known LFault LeRet LockE Move MvLbl RoR Slot "
              "Sound Start Step StopOk StuckAt Tbl ThrE ValidRuns Waits sys").split():
        names["SSA.SC.Pool." + n] = "SSA.Pool." + n

    def normalize(x):
        if isinstance(x, list):
            return [normalize(y) for y in x]
        if isinstance(x, str):
            prefix = x
            while prefix:
                if prefix in names:
                    return names[prefix] + x[len(prefix):]
                prefix = prefix.rpartition(".")[0]
        return x

    if port.keys() != author.keys():
        raise ValueError("Different compiled inventories")
    for name, body in author.items():
        if normalize(body) != port[name]:
            raise ValueError(f"Different compiled declaration {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local SSA-v2 Git store")
    parser.add_argument("--guard", type=Path, help="built lean directory at 5f8fd950")
    parser.add_argument("--ro", type=Path, help="built lean directory at 99f14096 or 25ea5482")
    parser.add_argument("--bin", type=Path, help="optional Lean 4.34.0 bin directory")
    args = parser.parse_args()
    if any(vars(args).values()) and not all((args.source, args.guard, args.ro)):
        parser.error("source comparison requires --source, --guard and --ro")
    with MAP.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if fingerprint(scripts(rows, args.source)) != SCRIPTS:
        raise ValueError("Changed declaration scripts")
    port = export(".", "port")
    if len(port) != 111 or fingerprint(port) != COMPILED:
        raise ValueError("Changed compiled declarations")
    if args.source:
        if list(manifest(args.source, rows)) != DELTA.read_text(encoding="utf-8").splitlines():
            raise ValueError("Changed source manifest")
        author = {}
        for pin, folder in [(GUARD, args.guard), (RO, args.ro)]:
            check_inputs(args.source, pin, folder, rows)
            author.update(export(folder, pin[:8], args.bin))
        compare(author, port, rows)
        print("Author source and compiled comparisons passed at both revisions.")
    print("Checked 100 source blocks, 111 compiled declarations, proof forwarding and owners.")


if __name__ == "__main__":
    main()
