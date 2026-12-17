"""Translate imports and older names in Krishnaswami's 1eb1e67f reference.

Read the original PoolUnifLeft.lean on stdin. Write the unsplit Lean
module to stdout for Audit.lean --compare, preserving all proof scripts.
"""

import hashlib
import re
import sys

data = sys.stdin.buffer.read()
if hashlib.sha256(data).hexdigest() != "002ad3891e9c8254bb0522540f8ce9236135cfe34f8e8a34afaca18a80c5ec5f":
    sys.exit("Expected lean/SSA/SC/Thread/PoolUnifLeft.lean at 1eb1e67f")

body = data.decode().split("\n", 3)[3]
body = body.replace("open SC\n", "open _root_.SSA.Pool\n")
body = body.replace("Env 𝔸 W", "SSA.Pool.Env 𝔸 W")
body = re.sub(r"\b(sans|one_ids|setThr_one|split_side|split_fits|split_brel)\b", r"\1D16", body)

# Preserve dot notation on the earlier Env type without a second definition.
params = body[body.index("variable {𝔸"):body.index("/-- The environment")]
before, after = body.split("variable [∀ k,", 1)
print("""module
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Thms
public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms

@[expose] public section""")
print(before + """end SC.Pool

namespace Pool.Env
export _root_.SSA.SC.Pool.Env (leftOnly)
end Pool.Env

namespace SC.Pool

""" + params + "variable [∀ k," + after, end="")
