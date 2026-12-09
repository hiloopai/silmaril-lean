#!/usr/bin/env python3
"""Variant ladder for one full chunk: `python3 -I benchmarks/blake3-chunk-perf/variants1024.py`
(defaults: every variant, 5 runs, 2 interleaved repetitions). Same harness and reference as
`bench.py`; `lib` is #6961's `Swar.chunkOutputNat`, `wide` the proved `Wide.tree` at width 1."""
import importlib.util, os, random, subprocess, sys, tempfile
sys.set_int_max_str_digits(0)
REPO=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
spec=importlib.util.spec_from_file_location("r",f"{REPO}/benchmarks/blake3-kernel/bench.py"); r=importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
H=open(f"{REPO}/benchmarks/blake3-kernel/Harness.lean").read().replace("import Lean\n","")
C=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"Variants1024.lean")).read()
fns=(sys.argv[1] if len(sys.argv)>1 else "lib,wide,C1024.chunkB,C1024.chunkC,C1024.chunkD,C1024.chunkE,C1024.chunkF,C1024.chunkG1,C1024.chunkG2,C1024.chunkG3,C1024.chunkG4,C1024.chunkG5").split(",")
runs=int(sys.argv[2]) if len(sys.argv)>2 else 5; reps=int(sys.argv[3]) if len(sys.argv)>3 else 2
src="import Lean\nimport Silmaril.Crypto.Blake3.Wide.Defs\n"+H+C+"\nopen Silmaril Silmaril.Crypto.Blake3\nset_option maxHeartbeats 0\n"
inputs=[("pattern",5,r.pattern(1024,17)),("random",0x123456789,random.Random(9).randbytes(1024))]
for rep in range(reps):
  for kind,idx,d in inputs:
    v=int.from_bytes(d,'little')
    for root in (False,True):
      exp=r.pack(r.chunk_output(idx,d,root)); rs="true" if root else "false"
      order = fns if rep%2==0 else fns[::-1]
      for f in order:
        if f=="lib": st=f"Swar.chunkOutputNat {rs} {idx} 1024 {v} = {exp}"
        elif f=="wide":
          if root: continue
          st=f"Wide.tree false 0 {idx} [{v}] = {exp}"
        else: st=f"{f} {rs} {idx} {v} = {exp}"
        src+=f'#kbench "{kind}\\troot={rs}\\t{f}" decide {runs} : {st}\n'
with tempfile.TemporaryDirectory() as t:
  p=os.path.join(t,"B.lean"); open(p,"w").write(src)
  res=subprocess.run(["lake","env","lean",p],cwd=REPO,capture_output=True,text=True)
for l in res.stdout.splitlines():
  if "KBENCH" in l: print(l.split("KBENCH\t",1)[1])
  elif "error" in l: print(l)
print(res.stderr[-2000:], file=sys.stderr)
