module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelSound.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section Ghost

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)]

variable {M₀ : Machine 𝔸 S₀ W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

/-- The RA machine with the ghost step, restricted to the actions of the machine, is the RA
machine. -/
theorem Over.restrict_machT : (R.machT El).restrict (ghostIncl 𝔸 S₀ El W).withView = R.MR :=
  Over.proof_restrict_machT R

variable {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S₀).R X} {p : Part 𝔸 Mem Fml}

/-- **A tree with no ghost node is RA-safe on the machine with the ghost step exactly if it is
RA-safe on the machine.** -/
theorem Over.rSafeD_ghost_iff :
    RSafeD (R.machT El) semR Q Sp D V
        (Tree.relabel (ghostIncl 𝔸 S₀ El W) ghostIncl_retBij c) p ↔
      RSafeD R.MR semR Q Sp D V c p :=
  Over.proof_rSafeD_ghost_iff R

end Ghost

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {semR₀ : RSem 𝔸 (Mem 𝔸) Fml} {Q₀ : RPostQ 𝔸 (Mem 𝔸) Fml X}
  {Sp₀ : RPostS 𝔸 (Mem 𝔸) Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X} {p₀ g₀ z₀ : Part 𝔸 (Mem 𝔸) Fml}

/-! ## A tree that is RA-safe in step 1, on the machine of the stage -/

omit [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The program of the stage that a tree of step 1 is: the relabelling of the tree without its
formulas. -/
theorem forget_inStage (c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) :
    Tree.forget (inStage c) = Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c) :=
  proof_forget_inStage c

/-- **A tree that is RA-safe in step 1 has no run that faults on the machine of the stage.**  The
tree is safe with the part `p₀`, beside a part `g₀` of the environment; the whole has no handle and
no lock, and its names are known.  The postconditions are monotone in the names known. -/
theorem inStage_not_faults [Nonempty Fml] (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂)
    (hs : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀) (hj : Join p₀ g₀ z₀)
    (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z₀ ⊆ D) :
    ¬ RPoolFaults (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c)), Views.init V) z₀.1 :=
  proof_inStage_not_faults hQ hSp hs hj hh hl hz

/-- **A tree that is RA-safe in step 1 returns, on the machine of the stage, what its postcondition
of step 1 says**, up to the new names of the run. -/
theorem inStage_exits [Nonempty Fml] (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂)
    (hs : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀) (hj : Join p₀ g₀ z₀)
    (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z₀ ⊆ D)
    {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸} {m' : Mem 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c)), Views.init V) z₀.1
      B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : Part 𝔸 (Mem 𝔸) Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Q₀ D₁ :=
  proof_inStage_exits hQ hSp hs hj hh hl hz hx

end Atomic

/-! ## From RA validity of a denotation of the calculus of step 1 -/

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sigD16} {l : Std.sigD16.LTy}
  {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
  {den : (Std.modelD16 𝔸).env Γ → (Std.thrD16 𝔸).Tr ((Std.modelD16 𝔸).lab l)}
  {Pre : (Std.modelD16 𝔸).env Γ → Set (LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml)}
  {γ : (Std.modelD16 𝔸).env Γ} {D : Finset 𝔸} {V : RA.View 𝔸}
  {q : LPart 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml}
  {c₁ : Tree (thrSigF 𝔸 (Std.thrD16 𝔸).Fml (Std.asigD16 𝔸)).R ((Std.modelD16 𝔸).lab l)}

/-- A denotation that is RA-valid, at an environment where it is the image of a tree `c₁` over the
standard actions: `c₁` is RA-safe on the machine of step 1, for the postconditions of
`RSafeAt`. -/
theorem rSafeD_of_rValidReg (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁) :
    RSafeD (RAV.mach 𝔸) ((overT 𝔸).semUp (Std.thrD16 𝔸).sem)
      ((overT 𝔸).upQ fun _ => postDD16 L γ q.2)
      ((overT 𝔸).upS fun _ => (∅ : Set (Part 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml))) D V c₁ q.1 :=
  proof_rSafeD_of_rValidReg hv hγ hq hcur hV hqD hc

variable {Fam : Type} [Nominal 𝔸 Fam]

/-- **(RA-T1) in the stage, for a denotation with no ghost node.**  A denotation of the calculus
of step 1 that is RA-valid at the standard model, at an environment where it is the image of a
tree `c₁` over the standard actions: `c₁`, as a tree of the stage, is RA-safe in the stage with
the part with no cell, for the meaning and the postconditions of step 1 read with no cell, and
every `app`. -/
theorem RValidReg.aSafe_inStage (app : Fam → Val 𝔸 → (Std.thrD16 𝔸).Fml)
    (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁) :
    Protocols.ASafe (stageSem Fam ((overT 𝔸).semUp (Std.thrD16 𝔸).sem)) app
      (stageQ Fam ((overT 𝔸).upQ fun _ => postDD16 L γ q.2))
      (stageS Fam ((overT 𝔸).upS fun _ => (∅ : Set (Part 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml))))
      D V (inStage c₁) (stagePart Fam q.1) :=
  Atomic.aSafe_inStage (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (rSafeD_of_rValidReg hv hγ hq hcur hV hqD hc)

variable {g₀ z₀ : Part 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml}

/-- **No run faults on the machine of the stage**, from RA validity of a denotation with no ghost
node: beside a part `g₀` of the environment, with no handle and no lock in the whole. -/
theorem RValidReg.inStage_not_faults [Nonempty (Std.thrD16 𝔸).Fml]
    (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁)
    (hj : Join q.1 g₀ z₀) (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z₀ ⊆ D) :
    ¬ RPoolFaults (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c₁)), Views.init V) z₀.1 :=
  Atomic.inStage_not_faults (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (rSafeD_of_rValidReg hv hγ hq hcur hV hqD hc) hj hh hl hz

/-- **A run that exits on the machine of the stage**, from RA validity of a denotation with no
ghost node: up to its new names it ends with a result and a part whose erasure is in the
postcondition of the typing, at a view that is current for the part. -/
theorem RValidReg.inStage_exits [Nonempty (Std.thrD16 𝔸).Fml]
    (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁)
    (hj : Join q.1 g₀ z₀) (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z₀ ⊆ D) {B : Finset 𝔸} {x : (Std.modelD16 𝔸).lab l} {V' : RA.View 𝔸}
    {m' : Mem 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c₁)), Views.init V) z₀.1
      B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : (Std.modelD16 𝔸).lab l) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸)
      (p₁ : Part 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        (x₁, (overT 𝔸).eraseP p₁) ∈ postDD16 L γ q.2 ∧ (overT 𝔸).Cur V₁ p₁.1 :=
  RValidReg.proof_inStage_exits hv hγ hq hcur hV hqD hc hj hh hl hz hx

end Atomic

end RAV

end SSA
