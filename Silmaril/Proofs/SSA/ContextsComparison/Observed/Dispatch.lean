module

public import Silmaril.Proofs.SSA.ContextsComparison.Observed.Read

/-! # Hiding the extra read after arbitrary non-stopping prefixes -/

public section

namespace SSA.ContextsComparison.Observed.Proofs

open Nom Ref SepAlg SSA.Std Machine
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "T" => thr A
local notation "M" => Model.Mt (model A)

variable {G : Ctx sig} {k : sig.LTy} {γ : (model A).env G} {tag : Val A → Obs}
  {K : LTyR (thr A).parts G k} {P : CAssn (thr A) G}
  {Q : Set ((model A).lab k × Part A (Heap A) (thr A).Fml)}
  {a : A} {D : Finset A} {p : Part A (Heap A) (thr A).Fml}
  {Z : Type} [Nominal A Z] {c : (thr A).Tr Z}

omit [Nominal A Z] in
private theorem grows : Monotone
    (fun E : Finset A => {q : Z × Part A (Heap A) (thr A).Fml | Ready K P a γ tag Q E q.2}) :=
  fun _ _ le _ h => ⟨h.1.trans le, h.2⟩

variable (ha : a ∈ D) (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) tag)
  (hc : (model A).Mt.SafeD (thr A).sem (fun E => {q | Ready K P a γ tag Q E q.2})
    (fun _ => ∅) D c p)
include ha hg ht hc

/-- Uniform even on token-dependent pinned fillings. -/
theorem dispatch_holed :
    Pool.Holed M (T).sem (regTy K P) (dispatch c a γ tag) (fun _ => Q) (fun _ => ∅) D p := by
  exact Pool.Holed.bind (sΨ := D) (Ψ := fun _ => readCall a γ tag)
    (fun _ _ le => grows le) (fun _ _ _ => subset_rfl) (Finset.Subset.refl _)
    (fun _ _ hr π h _ => readCall_support ha hg ht hr π h) (.tree hc)
    (fun _ _ _ le _ e => read_holed (le ha) (hg.trans le) (ht.mono (Finset.coe_subset.mpr le)) e)

/-- The comparison holds at open equivalence for every valid semantic
filling of the typed hole. Its code may contain arbitrary threads. -/
theorem dispatch_equiv (r : ContextHoles.Filling T G k)
    (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill) :
    Pool.Equiv M (T).sem D (dispatch c a γ tag r.toFill) (Tree.bind c fun _ => r.run γ) p := by
  have h₁ : FunSupports (↑D : Set A) (fun _ : Z => readCall a γ tag r.toFill) := by
    intro π h _
    exact readCall_support ha hg ht hr.1 π (by simpa only [Finset.union_empty] using h)
  have h₂ : FunSupports (↑D : Set A) (fun _ : Z => r.run γ) := by
    intro π h _
    rw [r.equivar, smul_eq_of_fixes_supp (fun x hx => h x (hg hx))]
  have step : ∀ E p', D ⊆ E → Ready K P a γ tag Q E p' →
      Pool.Equiv M (T).sem E (readCall a γ tag r.toFill) (r.run γ) p' := by
    rintro E p' le ⟨hp, v, hv, hm, _⟩
    exact read_equiv (le ha) (hg.trans le) (ht.mono (Finset.coe_subset.mpr le)) hp hv hm hr
      (Finset.empty_subset _)
  have pers : ∀ b, (M).PersAct b := Model.mt_persAct localAct Heap.w1
  constructor
  · exact Pool.LeS.bind_right Heap.w1 pers mt_equivariant mt_noInvent (T).sem_smul
      (fun _ _ le => grows le) (fun _ _ _ => subset_rfl) h₁ h₂ (Finset.Subset.refl _) hc
      (fun E _ p' le _ e => (step E p' le e).1)
  · exact Pool.LeS.bind_right Heap.w1 pers mt_equivariant mt_noInvent (T).sem_smul
      (fun _ _ le => grows le) (fun _ _ _ => subset_rfl) h₂ h₁ (Finset.Subset.refl _) hc
      (fun E _ p' le _ e => (step E p' le e).2)

end SSA.ContextsComparison.Observed.Proofs
