module

public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws that exchange two steps (note 4.8; lab-assertions-theory.md 5.3)

`inhale-inhale`, `exhale-exhale`, and `new-commute` for an action, for `inhale`, `exhale`,
`observe` and `new`.  In each the two sides are the two orders of two steps before the same
continuation; `Ren.swap` exchanges the two variables they bind.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- Exchange the two newest variables. -/
def Ren.swap {S : Sig} {Γ : Ctx S} {A B : S.Ty} : Ren (B :: A :: Γ) (A :: B :: Γ)
  | _, .z => .s .z
  | _, .s .z => .z
  | _, .s (.s x) => .s (.s x)

end SSA
