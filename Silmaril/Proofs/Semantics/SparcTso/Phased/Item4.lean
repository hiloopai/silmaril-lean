module

public import Silmaril.Semantics.SparcTso.Execution.Thms
public import Silmaril.Proofs.Semantics.SparcTso.Phased.Termination

/-!
# SPARC TSO phased executions: item 4 of the §3.6 proposition
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Phased

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Phased
open Silmaril.Semantics.Pomset

universe v w s

variable {Loc : Type v} {Val : Type w} {S : Type s}

theorem flattenLt_same {L : Type v} (E : Pomset.{0} (Pomset.{0} L)) (e : E.E)
    (a b : (E.label e).E) : flattenLt E ⟨e, a⟩ ⟨e, b⟩ ↔ (E.label e).lt a b := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h (E.lt_irrefl e)
    · exact h
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem flattenLt_ne {L : Type v} (E : Pomset.{0} (Pomset.{0} L)) {e e' : E.E} (hne : e ≠ e')
    (a : (E.label e).E) (b : (E.label e').E) : flattenLt E ⟨e, a⟩ ⟨e', b⟩ ↔ E.lt e e' := by
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h hne
  · exact Or.inl

/-- `π₂(t :: ts) ≅ t.P; π₂(ts)` for a finite first phase. -/
def projCons (t : Triple Loc Val S) (ts : List (Triple Loc Val S)) (hfin : Finite t.2.1.E) :
    Iso (proj (ofList (t :: ts))) (seq t.2.1 (proj (ofList ts))) where
  toEquiv :=
    { toFun := fun x => match x with
        | ⟨⟨0, _⟩, a⟩ => ⟨.inl a, Or.inl rfl⟩
        | ⟨⟨i + 1, h⟩, a⟩ => ⟨.inr ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, a⟩, Or.inr hfin⟩
      invFun := fun y => match y with
        | ⟨.inl a, _⟩ => ⟨⟨0, Nat.succ_pos _⟩, a⟩
        | ⟨.inr ⟨⟨i, h⟩, a⟩, _⟩ => ⟨⟨i + 1, Nat.succ_lt_succ h⟩, a⟩
      left_inv := by rintro ⟨⟨_ | i, h⟩, a⟩ <;> rfl
      right_inv := by rintro ⟨a | ⟨⟨i, h⟩, a⟩, _⟩ <;> rfl }
  lt_iff x y := by
    rcases x with ⟨⟨_ | i, hi⟩, a⟩ <;> rcases y with ⟨⟨_ | j, hj⟩, b⟩
    · exact (flattenLt_same (relabel (fun t => t.2.1) (ofList (t :: ts))) ⟨0, hi⟩ a b).symm
    · refine ⟨fun _ => ?_, fun _ => trivial⟩
      exact (flattenLt_ne (relabel (fun t => t.2.1) (ofList (t :: ts)))
        (e := ⟨0, hi⟩) (e' := ⟨j + 1, hj⟩)
        (fun h => Nat.succ_ne_zero j (congrArg Fin.val h).symm) a b).2
        (show (0 : ℕ) < j + 1 from Nat.succ_pos j)
    · refine ⟨False.elim, fun h => ?_⟩
      have := (flattenLt_ne (relabel (fun t => t.2.1) (ofList (t :: ts)))
        (e := ⟨i + 1, hi⟩) (e' := ⟨0, hj⟩)
        (fun h => Nat.succ_ne_zero i (congrArg Fin.val h)) a b).1 h
      exact absurd (show i + 1 < 0 from this) (Nat.not_lt_zero _)
    · by_cases h : i = j
      · subst h
        exact (flattenLt_same (relabel (fun t => t.2.1) (ofList ts))
          ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a b).trans
          (flattenLt_same (relabel (fun t => t.2.1) (ofList (t :: ts))) ⟨i + 1, hi⟩ a b).symm
      · exact (flattenLt_ne (relabel (fun t => t.2.1) (ofList ts))
          (e := ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (e' := ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
          (fun h' => h (congrArg Fin.val h')) a b).trans
          ((show i < j ↔ i + 1 < j + 1 by omega).trans
          (flattenLt_ne (relabel (fun t => t.2.1) (ofList (t :: ts)))
            (e := ⟨i + 1, hi⟩) (e' := ⟨j + 1, hj⟩)
            (fun h' => h (Nat.succ.inj (congrArg Fin.val h'))) a b).symm)
  label_eq x := by rcases x with ⟨⟨_ | i, h⟩, a⟩ <;> rfl

/-- `π₂([]) ≅ ∅`. -/
def projNil : Iso (proj (ofList ([] : List (Triple Loc Val S)))) empty where
  toEquiv :=
    { toFun := fun x => x.1.elim0
      invFun := fun a => a.elim
      left_inv := fun x => x.1.elim0
      right_inv := fun a => a.elim }
  lt_iff x := x.1.elim0
  label_eq x := x.1.elim0

/-- `π₂(ts) ≅ P₁;…;Pₙ` when every phase is finite. -/
noncomputable def projList : ∀ (ts : List (Triple Loc Val S)), (∀ t ∈ ts, Finite t.2.1.E) →
    Iso (proj (ofList ts)) (seqList (ts.map fun t => t.2.1))
  | [], _ => projNil
  | t :: ts, h => (projCons t ts (h t List.mem_cons_self)).trans
      (seqCongr (Iso.refl _) (projList ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')))

theorem listChain_next {σ : BState Loc Val} {t t' : Triple Loc Val (BState Loc Val)}
    {ts : List (Triple Loc Val (BState Loc Val))} [DecidableEq Loc]
    (h : ListChain Exec BState.upd σ (t :: t' :: ts)) : t'.1 = t.2.2 := by
  obtain ⟨-, hv, hrest⟩ := h
  have h1 : t'.1 = BState.upd t.1 t.2.2 := by
    cases ts <;> exact hrest.1
  rw [h1]
  exact Exec.upd_snd (r := (t.1, t.2.2)) hv.2

/-- `π₂([t]) ≅ t.P`. -/
noncomputable def projListSingle (t : Triple Loc Val S) (hfin : Finite t.2.1.E) :
    Iso (proj (ofList [t])) t.2.1 :=
  (projCons t [] hfin).trans ((seqCongr (Iso.refl _) projNil).trans (seqEmpty _))

variable [DecidableEq Loc]

/-- Item 4: a finite chain of TSO phases `(σᵢ, Pᵢ, τᵢ)` from `σ` is an execution
`(σ, τₙ)` of `π₂ = P₁;…;Pₙ`. -/
theorem exec_proj_list : ∀ {σ : BState Loc Val} {ts : List (Triple Loc Val (BState Loc Val))}
    (_ : ListChain Exec BState.upd σ ts) (hne : ts ≠ []),
    (σ, (ts.getLast hne).2.2) ∈ Exec (proj (ofList ts))
  | _, [], h, _ => h.elim
  | σ, [t], ⟨h0, hv⟩, _ => by
      rw [Exec.iso (projListSingle t hv.1)]
      obtain ⟨σ', P, τ⟩ := t
      simp only at h0
      subst h0
      exact hv.2
  | σ, t :: t' :: ts, ⟨h0, hv, hrest⟩, _ => by
      have ih := exec_proj_list hrest (List.cons_ne_nil t' ts)
      rw [Exec.iso (projCons t (t' :: ts) hv.1)]
      obtain ⟨σ', P, τ⟩ := t
      simp only at h0 hv ih ⊢
      subst h0
      rw [Exec.upd_snd (r := (σ', τ)) hv.2] at ih
      rw [List.getLast_cons (List.cons_ne_nil t' ts)]
      exact Exec.seq hv.2 ih

theorem item4 {σ : BState Loc Val} {ts : List (Triple Loc Val (BState Loc Val))}
    {P : TPomset Loc Val} (h : ListChain Exec BState.upd σ ts)
    (e : Iso (proj (ofList ts)) P) (hne : ts ≠ []) :
    Nonempty (Iso P (seqList (ts.map fun t => t.2.1))) ∧
      (σ, (ts.getLast hne).2.2) ∈ Exec P := by
  refine ⟨⟨e.symm.trans (projList ts fun t ht =>
    (listChain_valid Exec BState.upd h t ht).1)⟩, ?_⟩
  rw [← Exec.iso e]
  exact exec_proj_list h hne

end Silmaril.Proofs.Semantics.SparcTso.Phased
