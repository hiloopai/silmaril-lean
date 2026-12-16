module

public import Silmaril.SSA.ImplementationMaps.Computations.Defs

import Silmaril.Proofs.SSA.ImplementationMaps.Computations

/-! Pure implementations, infinite silent expansion and failure of unconditional reflection. -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {f : S.EOp} (keep : F.body I.sched.ch.kind = none)

/-- Substitution compatibility determines the image of each pure instruction
from its one-variable template. -/
theorem value_pop {Γ : Ctx S} (F : Syntax I) (p : S.POp) (v : Tm S .pure Γ (S.psrc p)) :
    F.value (.pop p v) = (F.value (.pop p (.var .z))).subst (argument (F.value v)) :=
  Proofs.value_pop F p v

theorem computed_step (p : Tm S .pure [S.esrc f] (S.etrg f)) (hb : F.body f = some (returning p))
    (a : I.ty (S.esrc f)) (w : W) :
    (reduct F keep).mach.step ⟨f, a⟩ w = some {Res.mk ∅ (I.val p ((), a), w)} :=
  Proofs.computed_step keep p hb a w

theorem computed_attributes (p : Tm S .pure [S.esrc f] (S.etrg f)) (hb : F.body f = some (returning p)) :
    (reduct F keep).ReadOnly f ∧ (reduct F keep).Deterministic f :=
  Proofs.computed_attributes keep p hb

variable {B T : ActSig} {X : Type} (C : Code B T) (a : B.Act)

theorem silent_forever {x : B.R a} (h : C a = Tree.ret x) :
    expand C (repeatAction (X := X) a) = ⊥ :=
  Proofs.silent_forever C a h

variable [∀ k, Nominal 𝔸 (B.Arg k)] [∀ k, Nominal 𝔸 (B.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)] (M : Machine 𝔸 T W)

/-- At a divergent implementation the source faults and the target does not. -/
theorem divergent_fault (h : C a = ⊥) (w : W) :
    (pull M C).out (Tree.op a) w = none ∧ M.out (expand C (Tree.op a)) w = some {none} :=
  Proofs.divergent_fault C a M h w

end SSA.Ref.ImplementationMaps
