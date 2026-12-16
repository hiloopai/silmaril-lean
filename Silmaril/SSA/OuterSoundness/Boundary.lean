module

public import Silmaril.SSA.OuterSoundness.Sound
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms

import Silmaril.Proofs.SSA.OuterSoundness.Boundary

/-!
# A typed separation between pool and inner equations

Neel Krishnaswami gives tree counterexamples in `lean/SSA/Conc/EqPoolNoEff.lean`
at `f28b28f2346deebf0906de388dd946181c52a194`. This client derives a single whole-lock equation in the pinned
standard model and separates all three predicates. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
  (v : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ)

/-- Each environment admits an input owning the specified lock. -/
theorem whole_nonempty (γ : (model 𝔸).env Γ) : ((whole v R).sat γ).Nonempty :=
  Proofs.whole_nonempty v R γ

/-- A derived outer equation with two partial typings. -/
theorem roundTrip_eq :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg true (unitExit (thr 𝔸) Γ)
      (roundTrip v) (CTm.retUnit (thr 𝔸) Γ) (whole v R)) :=
  Proofs.roundTrip_eq v R

/-- No entry predicate holds at an acquire, even with whole ownership. -/
theorem roundTrip_no_effect (π : Pred) (γ : (model 𝔸).env Γ) (D : Finset 𝔸)
    (q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) :
    ¬ EffAt (effSem 𝔸) π (unitExit (thr 𝔸) Γ) γ D ((roundTrip v).den γ) q :=
  Proofs.roundTrip_no_effect v π γ D q

/-- In an inhabited environment the equation cannot be derived with the inner flag. -/
theorem roundTrip_not_inner (γ : (model 𝔸).env Γ) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (roundTrip v) (CTm.retUnit (thr 𝔸) Γ) (whole v R)) :=
  Proofs.roundTrip_not_inner v R γ

/-- For every effect predicate the standard pool relation fails the transfer requirement. -/
theorem not_keepsEffAt (π : Pred) : ¬ (poolEq 𝔸).KeepsEffAt (effSem 𝔸) π :=
  Proofs.not_keepsEffAt π

theorem not_keepsEff : ¬ (poolEq 𝔸).KeepsEff (effSem 𝔸) :=
  fun h => not_keepsEffAt .nb (h .nb)

end SSA.OuterSoundness
