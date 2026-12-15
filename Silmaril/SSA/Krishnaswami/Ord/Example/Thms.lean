module

public import Silmaril.SSA.Krishnaswami.Ord.Example.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Example.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord.Example

open Flow

theorem rooted : Rooted par :=
  proof_rooted

/-- `Σ | ·; ret(nat) ⊢ main{loop{body{}}}`. -/
theorem derives : iface.Derives all par := ⟨rooted, ⟨der⟩⟩

/-- The program of §3.4 is well-formed: `· ⊢ G ▷ ret(nat)`. -/
def wf : WfProg sig [] L := ⟨iface, prog, par, rooted, der⟩

/-- The tree `main{loop{}, body{}}` fails at `body`, which uses `i`. -/
theorem not_derives_flat : ¬ iface.Derives all flat :=
  proof_not_derives_flat

end SSA.Ord.Example
