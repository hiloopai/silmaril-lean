module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelCell.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.RA.Atomic.RelabelCell

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelCell.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section Lift

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W C : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type}

/-- A lifted part has the names of the part. -/
theorem supp_liftPart (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) (liftPart C p) = supp p :=
  proof_supp_liftPart p

/-- A formula is precise read with the unit exactly if it is precise. -/
theorem rPrecise_liftSem {semR : RSem 𝔸 W Fml} {P : Fml} :
    RPrecise (liftSem C semR) P ↔ RPrecise semR P :=
  proof_rPrecise_liftSem

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The postcondition of a child at `stop`, read with the unit. -/
theorem stopPost_liftSem (semR : RSem 𝔸 W Fml) (Qf : Fml) :
    stopPost (liftSem C semR) Qf = liftPostS C (stopPost semR Qf) :=
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem liftPostQ_empty :
    liftPostQ C (fun _ => (∅ : Set (X × RA.View 𝔸 × Part 𝔸 W Fml))) = fun _ => ∅ :=
  proof_liftPostQ_empty

end Lift

/-! ## RA-safety beside a component that no step reads -/

section Passive

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {W C : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]
  {M : Machine 𝔸 (S.withView 𝔸) W} {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 W Fml} {X : Type}
  [Nominal 𝔸 X] {Q : RPostQ 𝔸 W Fml X} {Sp : RPostS 𝔸 W Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **From the machine beside a component to the machine.**  A tree that is RA-safe on the machine
beside `C`, with a part that has the unit of `C`, for the meaning and the postconditions read with
the unit, is RA-safe on the machine.  Nothing is asked. -/
theorem RSafeD.of_passive
    (hs : RSafeD (M.passive C) (liftSem C semR) (liftPostQ C Q) (liftPostS C Sp) D V c
      (liftPart C p)) : RSafeD M semR Q Sp D V c p :=
  RSafeD.proof_of_passive hs

/-- **From the machine to the machine beside a component.**  A tree that is RA-safe on the machine
is RA-safe on the machine beside `C`, with the lifted part, for the meaning and the postconditions
read with the unit.  The postconditions are monotone in the names known: a frame of the state may
have names in the second component, and these are known after a step. -/
theorem RSafeD.passive (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (hs : RSafeD M semR Q Sp D V c p) :
    RSafeD (M.passive C) (liftSem C semR) (liftPostQ C Q) (liftPostS C Sp) D V c
      (liftPart C p) :=
  RSafeD.proof_passive hQ hSp hs

/-- **RA-safety beside a component that no step reads**, for postconditions that are monotone in
the names known. -/
theorem rSafeD_passive_iff (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) :
    RSafeD (M.passive C) (liftSem C semR) (liftPostQ C Q) (liftPostS C Sp) D V c
        (liftPart C p) ↔ RSafeD M semR Q Sp D V c p :=
  ⟨RSafeD.of_passive, RSafeD.passive hQ hSp⟩

end Passive

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {X : Type}

omit [Infinite 𝔸] in
theorem inclA_inj : (inclA 𝔸).Inj := ⟨Sum.inl_injective, fun _ => Function.injective_id⟩

omit [Infinite 𝔸] in
theorem inclA_withView : (inclA 𝔸).withView = incl 𝔸 := rfl

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A tree of step 1 has no atomic node in the stage. -/
theorem noAt_inStage (c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) : NoAt (inStage c) :=
  proof_noAt_inStage c

variable (𝔸 Fam) in
/-- The machine of the stage beside the cells, restricted to the actions of step 1, is the machine
of step 1 beside the cells. -/
theorem restrict_machC :
    (machC 𝔸 Fam).restrict (incl 𝔸) = (RAV.mach 𝔸).passive (FMap 𝔸 (ACell Fam)) :=
  proof_restrict_machC 𝔸 Fam

variable [Nominal 𝔸 X] {semR₀ : RSem 𝔸 (Mem 𝔸) Fml} {app : Fam → Val 𝔸 → Fml}
  {Q₀ : RPostQ 𝔸 (Mem 𝔸) Fml X} {Sp₀ : RPostS 𝔸 (Mem 𝔸) Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X} {p₀ : Part 𝔸 (Mem 𝔸) Fml}

/-- RA-safety of a tree of step 1 in the stage is RA-safety on the machine of step 1 beside the
cells: (TR2) (i) and the relabelling. -/
theorem aSafe_inStage_iff_passive {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml}
    {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {p : APart 𝔸 Fam Fml} :
    Protocols.ASafe semR app Q Sp D V (inStage c) p ↔
      RSafeD ((RAV.mach 𝔸).passive (FMap 𝔸 (ACell Fam))) semR Q Sp D V c p := by
  rw [Protocols.aSafe_iff_of_noAt (noAt_inStage c), ← restrict_machC 𝔸 Fam]
  exact rSafeD_relabel_iff (M' := machC 𝔸 Fam) inclA_retBij inclA_inj

/-- **(TR2), from the stage to step 1.**  If the tree of step 1 is RA-safe in the stage, with the
part with no cell, for the meaning and the postconditions read with no cell, it is RA-safe in
step 1.  For every `app`; nothing is asked. -/
theorem rSafeD_of_aSafe_inStage
    (hs : Protocols.ASafe (stageSem Fam semR₀) app (stageQ Fam Q₀) (stageS Fam Sp₀) D V (inStage c)
      (stagePart Fam p₀)) : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀ :=
  RSafeD.of_passive (aSafe_inStage_iff_passive.1 hs)

/-- **(TR2), from step 1 to the stage.**  A tree that is RA-safe in step 1, for postconditions that
are monotone in the names known, is RA-safe in the stage, with the part with no cell, for the
meaning and the postconditions read with no cell.  For every `app`. -/
theorem aSafe_inStage (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂)
    (hs : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀) :
    Protocols.ASafe (stageSem Fam semR₀) app (stageQ Fam Q₀) (stageS Fam Sp₀) D V (inStage c)
      (stagePart Fam p₀) :=
  aSafe_inStage_iff_passive.2 (RSafeD.passive hQ hSp hs)

/-- **(TR2) for a whole tree.**  A tree of step 1 is RA-safe in the stage, with the part with no
cell, for the meaning and the postconditions read with no cell, exactly if it is RA-safe in
step 1; for postconditions that are monotone in the names known, and every `app`. -/
theorem aSafe_inStage_iff (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂) :
    Protocols.ASafe (stageSem Fam semR₀) app (stageQ Fam Q₀) (stageS Fam Sp₀) D V (inStage c)
        (stagePart Fam p₀) ↔ RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀ :=
  ⟨rSafeD_of_aSafe_inStage, aSafe_inStage hQ hSp⟩

end Atomic

end RAV

end SSA
