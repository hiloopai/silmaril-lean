module

public import Silmaril.SSA.MorphismCompleteness.HeapOracle
public import Silmaril.SSA.MorphismCompleteness.Extension

import Silmaril.Proofs.SSA.MorphismCompleteness.Interleaved

/-!
# The full sequential rule closure with (Ext)

New proofs for Neel Krishnaswami's *ssa-v2*, C4. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness

open _root_.SSA Ref BaseStructure
open AssertionCompleteness (realize)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {sg : Specs I} {e : EffAlg I} {j : Judg I e}

/-- The original calculus embeds without any hypothesis on the model. -/
theorem of_der (d : Der sg e j) : WithExt sg e j :=
  Proofs.of_der d

/-- Relative completeness when the typings themselves can use (Ext). -/
theorem of_typed {Γ l} {L : LTyR I Γ l} {r s : RTm I Γ l .reg} {P : Assn I Γ} {ε δ : e.E Γ}
    (a : WithExt sg e (.reg .part L r P ε)) (b : WithExt sg e (.reg .part L s P δ))
    (eq : EqReg L r s P) : WithExt sg e (.eqReg L r s P) :=
  Proofs.of_typed a b eq

/-- Soundness with exactly the hypotheses of the original `Der.sound`. -/
theorem sound (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hv : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (ha : ∀ {Γ l} (L : LTyR I Γ l) r s P, sg.ax L r s P → EqReg L r s P)
    (d : WithExt sg e j) : j.Valid :=
  Proofs.sound hE hI hW1 hW2 hv ha d

open Std AllocationFreshness

variable {G : Specs (model N)} {E : EffAlg (model N)} {i : Judg (model N) E}

/-- Arbitrary interleaving preserves the allocation exception bound. The
original table may be any sound one with bounded substituted entries. -/
theorem interleaved_bound (hs : G.sp .alloc = allocSpec) (hv : ∀ f, (G.sp f).Valid (G.fresh f))
    (ha : ∀ {Γ l} (L : LTyR (model N) Γ l) r s P, G.ax L r s P → EqReg L r s P)
    (hb : BoundedEntries G) (d : WithExt G E i) : Invariant i :=
  Proofs.interleaved_bound hs hv ha hb d

/-- Negative answer to C4 with the pinned standard specifications, full
entailment oracle and unrestricted placement of the proposed region rule. -/
theorem not_C4 (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ WithExt (specs N) E (.eqReg L r s .top) :=
  Proofs.not_C4 E

end Silmaril.SSA.MorphismCompleteness
