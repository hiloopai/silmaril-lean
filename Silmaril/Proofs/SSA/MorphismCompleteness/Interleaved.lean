module

public import Silmaril.SSA.MorphismCompleteness.HeapOracle
public import Silmaril.SSA.MorphismCompleteness.Extension

/-!
# The full sequential rule closure with (Ext)

New proofs for Neel Krishnaswami's *ssa-v2*, C4. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Proofs

open _root_.SSA Ref BaseStructure
open AssertionCompleteness (realize)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {sg : Specs I} {e : EffAlg I} {j : Judg I e}

/-- The original calculus embeds without any hypothesis on the model. -/
theorem of_der (d : Der sg e j) : WithExt sg e j := by
  refine induction_step (motive := WithExt sg e) ?_ (toOn d)
  exact fun _ _ _ h => .step h (fun _ a => a.2)

/-- Relative completeness when the typings themselves can use (Ext). -/
theorem of_typed {Γ l} {L : LTyR I Γ l} {r s : RTm I Γ l .reg} {P : Assn I Γ} {ε δ : e.E Γ}
    (a : WithExt sg e (.reg .part L r P ε)) (b : WithExt sg e (.reg .part L s P δ))
    (eq : EqReg L r s P) : WithExt sg e (.eqReg L r s P) := by
  have h := (eqReg_iff.mp eq).2.2
  exact .points a b h.subset h.symm.subset

/-- Replace only the table, retaining the same specifications and freshness flags. -/
private theorem transport_step {T : Specs I} (hsp : T.sp = sg.sp) (hf : T.fresh = sg.fresh)
    (ha : ∀ {Γ l} (L : LTyR I Γ l) r s P, sg.ax L r s P → T.ax L r s P)
    {c} (h : Step sg e (Der T e) c j) : Der T e j := by
  cases sg
  cases T
  cases hsp
  cases hf
  cases h <;> rule_by_tag SSA.Ref.Der <;> first | assumption | exact ha _ _ _ _ ‹_›

/-- Compile an extended proof to any table that absorbs its own final (Ext) steps. -/
private theorem compile {T : Specs I} (hsp : T.sp = sg.sp) (hf : T.fresh = sg.fresh)
    (ha : ∀ {Γ l} (L : LTyR I Γ l) r s P, sg.ax L r s P → T.ax L r s P)
    (accept : ∀ {Γ l} (L : LTyR I Γ l) r s P, ExtReg T e L r s P → T.ax L r s P)
    (d : WithExt sg e j) : Der T e j := by
  induction d with
  | step h _ ih => exact transport_step hsp hf ha (step_mono ih h)
  | points _ _ f g a b =>
    have h := Der.ax (𝓔 := e) (Subst.id _) .emp (accept _ _ _ _ ⟨⟨_, a⟩, ⟨_, b⟩, f, g⟩)
    simpa only [subst_id, LTyR.substS_id, Assn.substS_id, LTyR.star_emp, Std.star_emp] using h


/-- Soundness with exactly the hypotheses of the original `Der.sound`. -/
theorem sound (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hv : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (ha : ∀ {Γ l} (L : LTyR I Γ l) r s P, sg.ax L r s P → EqReg L r s P)
    (d : WithExt sg e j) : j.Valid := by
  let T : Specs I := { sg with ax := EqReg }
  have ok {i} (a : Der T e i) : i.Valid :=
    Der.sound (Sg := T) hE hI hW1 hW2 hv (fun _ _ _ _ h => h) a
  exact ok (compile (sg := sg) (T := T) rfl rfl ha (fun _ _ _ _ h => ((extReg_iff ok).mp h).2.2) d)

open Std AllocationFreshness

variable {G : Specs (model N)} {E : EffAlg (model N)} {i : Judg (model N) E}

/-- Arbitrary interleaving preserves the allocation exception bound. The
original table may be any sound one with bounded substituted entries. -/
theorem interleaved_bound (hs : G.sp .alloc = allocSpec) (hv : ∀ f, (G.sp f).Valid (G.fresh f))
    (ha : ∀ {Γ l} (L : LTyR (model N) Γ l) r s P, G.ax L r s P → EqReg L r s P)
    (hb : BoundedEntries G) (d : WithExt G E i) : Invariant i := by
  let T : Specs (model N) := { G with
    ax := fun L r s P => EqReg L r s P ∧ ∀ {Δ} (σ : Subst _ Δ),
      Bounded (L.substS σ) (r.subst σ) (P.substS σ) ∧ Bounded (L.substS σ) (s.subst σ) (P.substS σ) }
  have ok {j} (a : Der T E j) : j.Valid :=
    Der.sound (Sg := T) equivariant noInvent Heap.w1 w2 hv (fun _ _ _ _ h => h.1) a
  apply invariant (sg := T) hs hv (fun _ _ _ _ h => h.1) (fun _ _ _ _ h σ => h.2 σ)
  refine compile (sg := G) (T := T) rfl rfl (fun L r s P h => ⟨ha L r s P h, hb L r s P h⟩) ?_ d
  intro Γ l L r s P h
  exact ⟨((extReg_iff ok).mp h).2.2, fun σ =>
    ⟨typing_bound_subst (sg := T) hs ok h.left.choose_spec σ,
     typing_bound_subst (sg := T) hs ok h.right.choose_spec σ⟩⟩

/-- Negative answer to C4 with the pinned standard specifications, full
entailment oracle and unrestricted placement of the proposed region rule. -/
theorem not_C4 (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ WithExt (specs N) E (.eqReg L r s .top) := by
  refine ⟨(counterexample E).1, fun d => ?_⟩
  have b := interleaved_bound (G := specs N) rfl specs_valid
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) d
  exact not_uniform (Γ := []) () (direct_uniform b.1)

end Silmaril.SSA.MorphismCompleteness.Proofs
