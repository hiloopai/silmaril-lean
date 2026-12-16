module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffInst.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEqPsi.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqEff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type keeps the predicates of effects
(notes/concurrent/theorems.md (T4) (b), (c))

What `eq-effect` asks of an equality of thread trees (`EqSem.KeepsEff`, and `EqSem.KeepsEffAt`
at one predicate, `Conc/EqEff.lean`), for the instance of equality at a type (`EqSem.ofTEq`) and
the predicates of effects of the model (`EffSem.std`).

* `keepsEffAt_ofTEq_ro`, `keepsEffAt_ofTEq_det`, `keepsEffAt_ofTEq_nb`: **equality at a type
  keeps `ro`, `det` and `nb`.**  From `Machine.PiSafe.of_teq_ro`, `Machine.PiSafe.of_teq_det`,
  `Machine.PiSafe.of_teq_nb` (`Thread/PiSafeTEqPsi.lean`).  The hypotheses are those of the
  instance and local actions; there is none on the postcondition.  For `ro` and `det` it is used
  that no thread generator has the predicate (`thrGen_ro`, `thrGen_det`).
* `keepsEff_ofTEq`: **(T4) (b)**: so equality at a type keeps the predicates of effects.
* `CEffReg.of_teq`: (T4) (c): the first of two regions equal at the type has the effect clause of
  the second.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

section TEq

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

/-- **Equality at a type keeps `ro`.** -/
theorem keepsEffAt_ofTEq_ro :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEffAt (EffSem.std hE hI hW1 hL) .ro :=
  proof_keepsEffAt_ofTEq_ro hE hI hW1 hL hLP

/-- **Equality at a type keeps `det`.**  No thread generator has `det`. -/
theorem keepsEffAt_ofTEq_det :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEffAt (EffSem.std hE hI hW1 hL) .det :=
  proof_keepsEffAt_ofTEq_det hE hI hW1 hL hLP

/-- **Equality at a type keeps `nb`.** -/
theorem keepsEffAt_ofTEq_nb :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEffAt (EffSem.std hE hI hW1 hL) .nb :=
  proof_keepsEffAt_ofTEq_nb hE hI hW1 hL hLP

/-- **(T4) (b) for equality at a type**: it keeps the predicates of effects. -/
theorem keepsEff_ofTEq :
    (EqSem.ofTEq T hE hI hW1 hLP).KeepsEff (EffSem.std hE hI hW1 hL) :=
  proof_keepsEff_ofTEq hE hI hW1 hL hLP

/-- **(T4) (c) for equality at a type**: the first of two regions equal at the type has the effect
clause of the second. -/
theorem CEffReg.of_teq {δ : Fx} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (he : CEqReg (EqSem.ofTEq T hE hI hW1 hLP) L r r' P)
    (h : CEffReg (EffSem.std hE hI hW1 hL) L r' P δ) :
    CEffReg (EffSem.std hE hI hW1 hL) L r P δ :=
  CEffReg.of_eq hW1 (keepsEff_ofTEq hE hI hW1 hL hLP) he h

end TEq

end Ref

end SSA
