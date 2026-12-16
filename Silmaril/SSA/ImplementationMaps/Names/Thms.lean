module

public import Silmaril.SSA.ImplementationMaps.Names.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Names

/-! # Nonfresh outcomes and retained allocation in Krishnaswami's model pullback -/

public section

namespace SSA.Ref.ImplementationMaps

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 T W} {C : Code S T} {a : S.Act}

/-- Internal allocation is allowed if no bound name survives in either
the result or the final state. -/
theorem unbound_iff : Unbound (pull M C) a ↔
    ∀ w, Accepts M (C a) w → ∀ B x v, M.Exits (C a) w B x v → Disjoint B (supp (x, v)) :=
  Proofs.unbound_iff

/-- It suffices to check each primitive occurring in the implementing tree. -/
theorem unbound_of_acts (h : Acts (Unbound M) (C a)) : Unbound (pull M C) a :=
  Proofs.unbound_of_acts h

variable {Sg : Sig} {I : Model 𝔸 Sg W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  {a : (actSigOf Sg I.base).Act}

/-- Retaining an operation preserves exactly the nonempty steps. -/
theorem retained_some (ha : F.body a.kind = none) {w O} :
    (reduct F keep).mach.step a w = some O ↔ I.mach.step a w = some O ∧ O.Nonempty :=
  Proofs.retained_some keep ha

/-- Under (I0) the entire step, including any fault, is unchanged. -/
theorem retained_eq (ha : F.body a.kind = none) (w : W) (h0 : I.mach.step a w ≠ some ∅) :
    (reduct F keep).mach.step a w = I.mach.step a w :=
  Proofs.retained_eq keep ha w h0

theorem retained_unbound (ha : F.body a.kind = none) (h : Unbound I.mach a) :
    Unbound (reduct F keep).mach a :=
  fun w O hs => h w O ((retained_some keep ha).mp hs).1

theorem retained_allocation (ha : F.body a.kind = none) {loc : 𝔸 → (actSigOf Sg I.base).R a}
    (h : Allocates I.mach a loc) : Allocates (reduct F keep).mach a loc :=
  fun w O hs => h w O ((retained_some keep ha).mp hs).1

end SSA.Ref.ImplementationMaps
