module

public import Silmaril.SSA.PowersetStructural.Defs
public import Silmaril.SSA.AssertionPowerset.HeapDerived.Thms
public import Silmaril.SSA.PowersetC1.HeapLaws
import Silmaril.Proofs.SSA.PowersetStructural.Data

/-! # Transport of signature and instruction equations

New proofs about the §4.7 rules of Neel Krishnaswami's historical
powerset calculus. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.PowersetStructural.Proofs

open _root_.SSA AssertionPowerset PowersetC1.Finite

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type u} {Γ : Ctx S} {L : S.LTy}
    {r s : Reg S Γ L} {U : Pred C I Γ .reg} {Q : Pred C I Γ (.lab L)} {Ax : Leaves.{u} C}

theorem declared (e : Ax r s U Q) : Instances C Ax r s U Q := by
  simpa only [LTm.subst_id, pull_id] using Instances.atSubst (.id Γ) e

theorem instances_closed (C : Spec H S) (Ax : Leaves.{u} C) :
    SubstClosed C (Instances C Ax) := by
  intro I Γ Δ L τ r s U Q e
  cases e with
  | atSubst σ h =>
    rw [LTm.subst_subst, LTm.subst_subst, ← pull_comp, ← pull_comp]
    exact .atSubst (σ.comp τ) h

theorem instances_iff (closed : SubstClosed C Ax) : Instances C Ax r s U Q ↔ Ax r s U Q := by
  refine ⟨?_, declared⟩
  rintro ⟨σ, e⟩
  exact closed σ _ _ _ _ e

theorem schemas_closed (A : C.Schemas)
    (change : ∀ {L} {p q p' q' : C.Point L} {F},
      Spec.Step p' p → Spec.Step q' q → A p q F → A p' q' F) :
    SubstClosed C (fromSchemas.{u} C A) := by
  intro I Γ Δ L σ r s U Q e i δ
  obtain ⟨F, a, h⟩ := e i (C.interp.subst σ δ)
  exact ⟨F, change (.subst σ r) (.subst σ s) a, h⟩

section Heap

open HeapTheory Relation

variable (D : Data) [DecidableEq D.Loc] {L : D.sig.LTy} {p q p' q' : D.spec.Point L}
    {F : Set D.State}

-- Read and write-same use the right endpoint at one particular
-- result. Change that continuation point and retain all other ones.
private theorem specialize_front {f : Kind} {a : D.Input f} {k : D.Output f → D.spec.Point L}
    (h : Front D p f a k) (x : D.Output f) (r : EqvGen Spec.Step p' p)
    (s : EqvGen Spec.Step q' (k x)) :
    ∃ k', Front D p' f a k' ∧ k' x = q' := by
  classical
  refine ⟨fun y => if y = x then q' else k y, .change r h ?_, ite_eq_left rfl⟩
  intro y
  by_cases e : y = x
  · subst y
    exact ite_eq_left rfl ▸ .symm _ _ s
  · rw [ite_eq_right e]
    exact .refl _

theorem heap_change (l : Law D p q F) (r : EqvGen Spec.Step p' p) (s : EqvGen Spec.Step q' q) :
    Law D p' q' F := by
  cases l with
  | read a =>
    obtain ⟨_, h, e⟩ := specialize_front D a _ r s
    rw [← e]
    exact .read h
  | writeSame a =>
    obtain ⟨_, h, e⟩ := specialize_front D a _ r s
    rw [← e]
    exact .writeSame h
  | writeWrite a b =>
    exact .writeWrite (.change r a (fun _ => .symm _ _ s)) (.change s b (fun _ => .refl _))
  | writeFree a b =>
    exact .writeFree (.change r a (fun _ => .symm _ _ s)) (.change s b (fun _ => .refl _))
  | allocWrite a b c =>
    exact .allocWrite (.change r a (fun _ => .refl _)) b (.change s c (fun _ => .refl _))
  | allocFree a b =>
    exact .allocFree (.change r a (fun _ => .refl _))
      (fun x => .change (.refl _) (b x) (fun _ => .symm _ _ s))
  | commute m e e' sep a b c d =>
    exact .commute m e e' sep (.change r a (fun _ => .refl _)) b (.change s c (fun _ => .refl _)) d

theorem heap_closed : SubstClosed D.spec (fromSchemas.{u} D.spec (Law D)) :=
  schemas_closed (C := D.spec) (Law D) (fun r s a => heap_change D a (.rel _ _ r) (.rel _ _ s))

theorem uniform_closed (c : PowersetC1.Call D) :
    SubstClosed (PowersetC1.spec D c) (fromSchemas.{u} (PowersetC1.spec D c) (PowersetC1.uniform D c)) := by
  apply schemas_closed
  intro L p q p' q' F r s h d
  have a := Spec.step_eval (PowersetComparison.step (C := PowersetC1.spec D c) (PowersetC1.spec D d).impl.eop r)
  have b := Spec.step_eval (PowersetComparison.step (C := PowersetC1.spec D c) (PowersetC1.spec D d).impl.eop s)
  unfold PowersetC1.under
  rw [a, b]
  exact h d

/-- The initial example of the powerset note, with one proof even
for infinitely many addresses and contents. The exit can record
the cell at the address with its returned value. -/
theorem known_read {Γ : Ctx D.sig} (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value) :
    Proof D.spec (fromSchemas D.spec (Law D)) (I := Unit) (load D l) (.app .stoup v)
      (fun _ γ _ => {Heap.cell (D.spec.interp.interpP l γ) (D.spec.interp.interpP v γ)})
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}) := by
  let R : Pred D.spec Unit Γ (.lab (.arr D.value)) := fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}
  refine .given ?_ ?_ (.app v (.stoup R))
  · intro _ γ
    let z := D.spec.interp.interpP v γ
    let r : Reg D.sig (D.value :: Γ) (.arr D.value) := .app .stoup (.var .z)
    have b : Spec.Step (C := D.spec) ⟨.app .stoup v, γ, .unit⟩ ⟨r, (γ, z), .unit⟩ := by
      have h := Spec.Step.subst (C := D.spec) (γ := γ) (P := .reg) (x := .unit) ((Subst.id Γ).cons v) r
      rw [Interp.subst_cons, Interp.subst_id] at h
      simp only [r, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure] at h
      exact h
    have a := Law.read (v := z) (Front.op (D := D) (f := .read) (γ := γ) l r)
    exact ⟨_, heap_change D a (.refl _) (.rel _ _ b),
      fun h hh => ⟨h, SepAlg.emp, hh, trivial, SepAlg.join_emp h⟩⟩
  · apply (PowersetNormal.finite_iff_pointwise (PowersetNormal.heapGhosts D)).mpr
    intro i γ x
    exact .conseq (load_typed D l γ x) (fun _ hw => ⟨_, hw.symm⟩) le_rfl

/-- A label that reads the cell again can pass on the received value instead. -/
theorem read_label {Γ : Ctx D.sig} (l : Tm D.sig .pure Γ D.addr) :
    Proof D.spec (fromSchemas D.spec (Law D)) (I := Unit)
      (.lam (load D (l.wk (B := D.value)))) .stoup
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x})
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}) := by
  let Q : Pred D.spec Unit Γ (.lab (.arr D.value)) := fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}
  have h := known_read D (l.wk (B := D.value)) (.var .z)
  simp only [Tm.wk, Interp.interpP_ren, Interp.ren_wk, Interp.interpP, Interp.var] at h
  have a : Proof D.spec (fromSchemas D.spec (Law D)) (.lam (load D l.wk)) (.lam (.app .stoup (.var .z))) Q Q :=
    .lam (Q := Q) h
  exact .trans a (.plain (.arr_eta .stoup) (endpoints a).2 (.stoup Q))

end Heap
end Silmaril.SSA.PowersetStructural.Proofs
