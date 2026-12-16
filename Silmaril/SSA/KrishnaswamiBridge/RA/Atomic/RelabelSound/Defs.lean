module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelCell.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelSound.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# A program of step 1 on the machine of the stage (notes/concurrent/ra/cas.md 5.3, (TR2))

What RA-safety in step 1 gives for a tree of step 1 run on the machine with atomic locations
(`Atomic.mach`), by (TR2) for a whole tree (`aSafe_inStage`, `RA/Atomic/RelabelCell.lean`) and the
theorems for a closed program of the stage (`aSafe_not_faults`, `aSafe_exits`,
`RA/Atomic/WorldAt.lean`).

* `inStage_not_faults`, `inStage_exits`: a tree over the actions of step 1 that is RA-safe in
  step 1, relabelled, has no run of the RA pool on `Atomic.mach` that faults; a run that exits has,
  up to its new names, a result, a view and a part in the postcondition of step 1.  The program
  that is run is the relabelling of the tree without its formulas (`Tree.forget_relabel`).
* `ghostIncl`, `Over.restrict_machT`, `Over.rSafeD_ghost_iff`: the actions of a machine are among
  those of the machine with the ghost step; a tree with no ghost node is RA-safe on the machine
  with the ghost step exactly if it is RA-safe on the machine.
* `RValidReg.aSafe_inStage`, `RValidReg.inStage_not_faults`, `RValidReg.inStage_exits`: the same
  from RA validity of a denotation of the calculus of step 1 at the standard model, which is the
  conclusion of (RA-T1) (`RAV.sound_ra_std`, `RA/SafetyInst.lean`), **for a denotation that is the
  image of a tree over the standard actions**: one with no ghost node.

The trees of the calculus of step 1 are over the actions of the model and the ghost operations
(`Ref.Model.sig`), and the machine of the stage has no ghost step.  So the last three statements
have the hypothesis that the denotation has no ghost node, as an equation; no theorem here says of
which terms it holds.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

/-! ## A tree with no ghost node, on the machine with the ghost step -/

section Ghost

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)]

variable (𝔸 S₀ El W) in
/-- The inclusion of the actions of `S₀` in those of `S₀` with the ghost operations. -/
def ghostIncl : ActSig.Hom 𝔸 S₀ (ghostSig 𝔸 S₀ El W) where
  kind := Sum.inl
  arg _ a := a
  ret _ b := b
  arg_smul _ _ _ := rfl
  ret_smul _ _ _ := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ghostIncl_retBij : (ghostIncl 𝔸 S₀ El W).RetBij := fun _ => Function.bijective_id

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ghostIncl_inj : (ghostIncl 𝔸 S₀ El W).Inj :=
  ⟨Sum.inl_injective, fun _ => Function.injective_id⟩

end Ghost

end RAV

end SSA
