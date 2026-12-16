module

public import Silmaril.SSA.BaseStructure.Weakening.Defs
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Terms
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Rules
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Code
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Failure

/-!
# Weakening can lose determinism

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Weakening.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

private abbrev V : Std.sig.Ty := .base .val
private abbrev N : Std.sig.Ty := .base .loc
private abbrev U : Std.sig.Ty := .unit

private theorem den_forward (r : RTm (Std.model 𝔸) Γ (.arr V) .reg)
    (γ : (Std.model 𝔸).env Γ) : (forward r).den γ = r.den γ := by
  simp only [forward, RTm.den, Model.val, Model.var]
  exact Tree.bind_ret _

private theorem branch_step (r s : RTm (Std.model 𝔸) Γ (.arr V) .reg)
    (γ : (Std.model 𝔸).env Γ) (w : Heap 𝔸) (b : Sum Unit Unit) :
    (Std.model 𝔸).M.Step ((branch r s).den γ) w ∅
      (b.elim (fun _ => r.den γ) (fun _ => s.den γ)) w := by
  let a : (Std.model 𝔸).sig.Act := ⟨.inl Std.SEOp.ch, PUnit.unit⟩
  let k : Sum Unit Unit → (Std.model 𝔸).T (Val 𝔸) :=
    fun t => t.elim (fun _ => r.den γ) (fun _ => s.den γ)
  have he : (branch r s).den γ = Tree.node a k := by
    unfold branch
    rw [RTm.den]
    simp only [Model.val, Model.act, actT, Tree.op]
    erw [Tree.bind_node]
    apply congrArg (Tree.node a)
    funext z
    erw [Tree.ret_bind]
    cases z <;> simp only [RTm.den, Model.val, Model.var, k, Sum.elim] <;> erw [RTm.den_wk, RTm.den_wk]
  refine ⟨a, k, _, b, he, Std.step_ch PUnit.unit w, ?_, Finset.empty_subset _,
    ⟨_, (branch r s).supports_den γ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact Or.inr rfl

private theorem same_out (r s : RTm (Std.model 𝔸) Γ (.arr V) .reg)
    (γ : (Std.model 𝔸).env Γ) (w : Heap 𝔸)
    (hr : ¬ (Std.model 𝔸).M.Faults (r.den γ) w)
    (hs : ¬ (Std.model 𝔸).M.Faults (s.den γ) w)
    (tr : ¬ (Std.model 𝔸).M.Diverges (r.den γ) w ∧ ¬ (Std.model 𝔸).M.Blocked (r.den γ) w)
    (ts : ¬ (Std.model 𝔸).M.Diverges (s.den γ) w ∧ ¬ (Std.model 𝔸).M.Blocked (s.den γ) w)
    (det : (Std.model 𝔸).M.OneOut ((branch r s).den γ) w) :
    (Std.model 𝔸).M.out (r.den γ) w = (Std.model 𝔸).M.out (s.den γ) w := by
  have hi : (Std.model 𝔸).M.NoInvent := Machine.withGhost_noInvent Std.noInvent Heap.w1
  obtain ⟨A, a, p, ea⟩ := Machine.exists_exit hi (r.supports_den γ) hr tr.2 tr.1
  obtain ⟨B, b, q, eb⟩ := Machine.exists_exit hi (s.supports_den γ) hs ts.2 ts.1
  have e1 := branch_step r s γ w (.inl ())
  have e2 := branch_step r s γ w (.inr ())
  refine Machine.out_eq_iff.mpr ⟨iff_of_false hr hs, fun _ => ⟨?_, iff_of_false tr.1 ts.1⟩⟩
  intro o
  constructor
  · rintro ⟨D, x, u, hex, rfl⟩
    refine ⟨B, b, q, eb, ?_⟩
    simpa only [Finset.empty_union] using det.exits_eq (.step e1 hex) (.step e2 eb)
  · rintro ⟨D, x, u, hex, rfl⟩
    refine ⟨A, a, p, ea, ?_⟩
    simpa only [Finset.empty_union] using det.exits_eq (.step e2 hex) (.step e1 ea)

private theorem no_det (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ ∀ γ : (Std.model 𝔸).env [N],
      (Std.model 𝔸).M.Det ((redirect .z (program 𝔸).wk).den γ) {emp} := by
  intro h
  apply separates (forward (direct 𝔸))
  rintro ⟨γ, a⟩ p hp g w j
  let δ : (Std.model 𝔸).env [N] := (γ, a)
  let r : RTm (Std.model 𝔸) [N] (.arr V) .reg := .new (storeLoad (.s .z))
  let s := (direct 𝔸).wk (A := N)
  have det := h δ p hp g w j
  change (Std.model 𝔸).M.OneOut ((forward (branch r s)).den δ) w at det
  rw [den_forward] at det
  obtain ⟨_, ht⟩ := exact_left 𝔸
  obtain ⟨_, hu⟩ := direct_total 𝔸
  have er : (aimed 𝔸).den δ = r.den δ := den_forward r δ
  have es : (forward (direct 𝔸)).den γ = s.den δ :=
    (den_forward _ γ).trans (RTm.den_wk (A := N) (direct 𝔸) γ a).symm
  have h₁ := (ht δ).1
  have h₂ := (hu γ).1
  rw [er] at h₁
  rw [es] at h₂
  rw [RTm.den_wk, es, er]
  exact same_out r s δ w (h₁.1 p hp g w j).1 (h₂.1 p hp g w j).1 (h₁.2 p hp g w j)
    (h₂.2 p hp g w j) det

/-- No weakened region typing in either mode can retain determinism. -/
theorem no_region_det (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (m : Mode) (ε : Fx)
    (hd : ε.det) :
    ¬ Der (specs 𝔸) (HeapTypicality.effects 𝔸) (wk (.base Std.SBase.loc) (regionTyping 𝔸 m ε)) := by
  intro d
  have h := sound (redirect_der d .z)
  exact no_det 𝔸 (fun γ => ((h γ).2 .det hd).1)

/-- Abstracting an unused unit argument gives the same failure for labels. -/
theorem no_label_det (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (m : Mode) (ε : Fx)
    (hd : ε.det) :
    ¬ Der (specs 𝔸) (HeapTypicality.effects 𝔸) (wk (.base Std.SBase.loc) (labelTyping 𝔸 m ε)) := by
  intro d
  have h := sound (redirect_der d .z)
  apply no_det 𝔸
  intro γ
  have hh := ((h γ PUnit.unit).2 .det hd).1
  change (Std.model 𝔸).M.Det
    (((redirect .z ((program 𝔸).wk (A := N))).wk (A := U)).den (γ, PUnit.unit)) {emp} at hh
  rwa [RTm.den_wk] at hh

/-- Weakening the equation between the two abstractions also fails. -/
theorem open_label_equation_underivable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ Der (specs 𝔸) (HeapTypicality.effects 𝔸) (wk (.base Std.SBase.loc) (labelEquation 𝔸)) := by
  intro d
  have h := sound (redirect_der d .z)
  apply separates (RTm.specTm .emp (result 𝔸))
  intro γ
  have hh := h.2.2 γ PUnit.unit
  change (Std.model 𝔸).M.Agree (((aimed 𝔸).wk (A := U)).den (γ, PUnit.unit))
    ((((RTm.specTm .emp (result 𝔸)).wk (A := N)).wk (A := U)).den (γ, PUnit.unit)) {emp} at hh
  rwa [RTm.den_wk, RTm.den_wk] at hh

/-- The excluded rule in the positive weakening theorem can be needed even for a total label. -/
theorem label_replace_needed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ On (specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (labelTyping 𝔸 .tot Fx.detNb) := by
  intro h
  exact no_label_det 𝔸 .tot Fx.detNb trivial (toDer (weaken (heapSubst 𝔸) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) (fun hn => hn rfl) h N))

end SSA.BaseStructure.Weakening.Proofs
