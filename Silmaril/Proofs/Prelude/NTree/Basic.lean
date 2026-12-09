module

public import Silmaril.Prelude.NTree.Defs
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Basic
import Init.Omega

/-! Core lemmas for `Silmaril.NTree`.  Imported (non-publicly) by the header `Thms.lean`. -/

public section
namespace Silmaril.Proofs.Prelude.NTree

open Silmaril Silmaril.NTree

universe u v
variable {α : Type u} {β : Type v}

/-! ## measure -/

@[simp] theorem measure_leaf (leafSize : α → Nat) (p : α) :
    measure leafSize (leaf p) = leafSize p := rfl

@[simp] theorem measureList_nil (leafSize : α → Nat) :
    measureList leafSize [] = 0 := rfl

@[simp] theorem measureList_cons (leafSize : α → Nat) (c : NTree α) (cs : List (NTree α)) :
    measureList leafSize (c :: cs) = measure leafSize c + measureList leafSize cs := rfl

@[simp] theorem measure_branch (leafSize : α → Nat) (cs : List (NTree α)) (csz : List Nat)
    (tot : Nat) :
    measure leafSize (branch cs csz tot) = measureList leafSize cs := rfl

/-! ## wf -/

@[simp] theorem wf_leaf (leafSize : α → Nat) (p : α) :
    wf leafSize (leaf p) = true := rfl

theorem wf_branch_iff {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat} {tot : Nat} :
    wf leafSize (branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧ wfChildren leafSize cs csz = true := by
  simp only [NTree.wf, Bool.and_eq_true, beq_iff_eq, and_assoc]

@[simp] theorem wfChildren_nil_nil (leafSize : α → Nat) :
    wfChildren leafSize [] [] = true := rfl

theorem wfChildren_cons_iff {leafSize : α → Nat} {c : NTree α} {cs : List (NTree α)}
    {s : Nat} {ss : List Nat} :
    wfChildren leafSize (c :: cs) (s :: ss) = true ↔
    wf leafSize c = true ∧ s = measure leafSize c ∧ wfChildren leafSize cs ss = true := by
  simp only [NTree.wfChildren, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem wfChildren_length {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat}
    (h : wfChildren leafSize cs csz = true) : cs.length = csz.length := by
  induction cs generalizing csz with
  | nil =>
    rcases csz with _ | ⟨s, ss⟩
    · rfl
    · simp [NTree.wfChildren] at h
  | cons c cs' ih =>
    rcases csz with _ | ⟨s, ss⟩
    · simp [NTree.wfChildren] at h
    · rw [wfChildren_cons_iff] at h; simp [ih h.2.2]

theorem wfChildren_get {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat}
    (h : wfChildren leafSize cs csz = true) (i : Fin cs.length) :
    wf leafSize (cs.get i) = true ∧
    csz.get ⟨i.val, (wfChildren_length h ▸ i.isLt)⟩ = measure leafSize (cs.get i) := by
  induction cs generalizing csz with
  | nil => exact Fin.elim0 i
  | cons c cs' ih =>
    rcases csz with _ | ⟨s, ss⟩
    · simp [NTree.wfChildren] at h
    · rw [wfChildren_cons_iff] at h
      obtain ⟨hcwf, hs, hrest⟩ := h
      cases i using Fin.cases with
      | zero => exact ⟨hcwf, hs⟩
      | succ i' => exact ih hrest i'

theorem wfChildren_measureList_eq {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat}
    (h : wfChildren leafSize cs csz = true) :
    measureList leafSize cs = csz.sum := by
  induction cs generalizing csz with
  | nil =>
    rcases csz with _ | ⟨_, _⟩
    · simp
    · simp [NTree.wfChildren] at h
  | cons c cs' ih =>
    rcases csz with _ | ⟨s, ss⟩
    · simp [NTree.wfChildren] at h
    · rw [wfChildren_cons_iff] at h
      obtain ⟨_, hmeasure, hrest⟩ := h
      simp only [measureList_cons, List.sum_cons, ← hmeasure, ih hrest]

/-! ## toList and toListChildren -/

@[simp] theorem toList_leaf (leafItems : α → List β) (p : α) :
    toList leafItems (leaf p) = leafItems p := rfl

@[simp] theorem toListChildren_nil (leafItems : α → List β) :
    toListChildren leafItems [] = [] := rfl

@[simp] theorem toListChildren_cons (leafItems : α → List β)
    (c : NTree α) (cs : List (NTree α)) :
    toListChildren leafItems (c :: cs) =
      toList leafItems c ++ toListChildren leafItems cs := rfl

@[simp] theorem toList_branch (leafItems : α → List β) (cs : List (NTree α)) (csz : List Nat)
    (tot : Nat) :
    toList leafItems (branch cs csz tot) = toListChildren leafItems cs := rfl

/-! `toList_length_eq_measure` requires mutual recursion because `NTree` is a nested inductive
    and `induction t` is not available.  We use `cases t` with a list helper.
    `termination_by sizeOf` provides a common `Nat`-valued measure for the mutual block. -/

mutual
  private theorem toList_length_eq_measure' {leafSize : α → Nat} {leafItems : α → List β}
      (hsize : ∀ p, (leafItems p).length = leafSize p)
      (t : NTree α) (hwf : wf leafSize t = true) :
      (toList leafItems t).length = measure leafSize t := by
    cases t with
    | leaf p => simp [hsize p]
    | branch cs csz tot =>
      rw [wf_branch_iff] at hwf
      obtain ⟨_, _, hwfc⟩ := hwf
      simp only [toList_branch, measure_branch]
      exact toListChildren_length_eq_measureList'' hsize cs csz hwfc
  termination_by sizeOf t

  private theorem toListChildren_length_eq_measureList'' {leafSize : α → Nat} {leafItems : α → List β}
      (hsize : ∀ p, (leafItems p).length = leafSize p)
      (cs : List (NTree α)) (csz : List Nat)
      (hwfc : wfChildren leafSize cs csz = true) :
      (toListChildren leafItems cs).length = measureList leafSize cs := by
    cases cs with
    | nil => simp
    | cons c cs' =>
      cases csz with
      | nil => simp [NTree.wfChildren] at hwfc
      | cons s ss =>
        rw [wfChildren_cons_iff] at hwfc
        obtain ⟨hcwf, _, hwfc'⟩ := hwfc
        simp only [toListChildren_cons, List.length_append, measureList_cons]
        have h1 := toList_length_eq_measure' hsize c hcwf
        have h2 := toListChildren_length_eq_measureList'' hsize cs' ss hwfc'
        omega
  termination_by sizeOf cs
end

theorem toList_length_eq_measure {leafSize : α → Nat} {leafItems : α → List β}
    (hsize : ∀ p, (leafItems p).length = leafSize p)
    {t : NTree α} (hwf : wf leafSize t = true) :
    (toList leafItems t).length = measure leafSize t :=
  toList_length_eq_measure' hsize t hwf

/-! ## findChild -/

private theorem findChild_go_succ (csz : List Nat) (k base : Nat) :
    NTree.findChild.go csz k (base + 1) =
    (NTree.findChild.go csz k base).map (fun p => (p.1 + 1, p.2)) := by
  induction csz generalizing k base with
  | nil => simp [NTree.findChild.go]
  | cons s ss ih =>
    simp only [NTree.findChild.go]
    by_cases hk : k < s
    · simp [hk]
    · simp only [hk, ite_false]
      exact ih (k - s) (base + 1)

theorem findChild_cons_lt {s : Nat} (ss : List Nat) {k : Nat} (hk : k < s) :
    NTree.findChild (s :: ss) k = some (0, k) := by
  simp [NTree.findChild, NTree.findChild.go, hk]

theorem findChild_cons_ge {s : Nat} (ss : List Nat) {k : Nat} (hk : ¬ k < s) :
    NTree.findChild (s :: ss) k =
    (NTree.findChild ss (k - s)).map (fun p => (p.1 + 1, p.2)) := by
  simp only [NTree.findChild, NTree.findChild.go, hk, ite_false]
  exact findChild_go_succ ss (k - s) 0

theorem findChild_lt_length {csz : List Nat} {k i lk : Nat}
    (h : NTree.findChild csz k = some (i, lk)) : i < csz.length := by
  induction csz generalizing k i lk with
  | nil => simp [NTree.findChild, NTree.findChild.go] at h
  | cons s ss ih =>
    by_cases hk : k < s
    · simp only [findChild_cons_lt _ hk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hi, _⟩ := h
      simp only [List.length_cons]; omega
    · rw [findChild_cons_ge ss hk] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', lk'⟩, hss, hi⟩ := h
      simp only [Prod.mk.injEq] at hi
      have hlt := ih hss
      simp only [List.length_cons]; omega

theorem findChild_lk_lt_size {csz : List Nat} {k i lk : Nat}
    (h : NTree.findChild csz k = some (i, lk)) :
    lk < csz.getD i 0 := by
  induction csz generalizing k i lk with
  | nil => simp [NTree.findChild, NTree.findChild.go] at h
  | cons s ss ih =>
    by_cases hk : k < s
    · simp only [findChild_cons_lt _ hk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hi, hlk⟩ := h
      simp only [← hi, ← hlk, List.getD_cons_zero]; exact hk
    · rw [findChild_cons_ge ss hk] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨i', lk'⟩, hss, hi⟩ := h
      simp only [Prod.mk.injEq] at hi
      rw [← hi.1, List.getD_cons_succ, ← hi.2]
      exact ih hss

theorem findChild_none_iff {csz : List Nat} {k : Nat} :
    NTree.findChild csz k = none ↔ csz.sum ≤ k := by
  induction csz generalizing k with
  | nil => simp [NTree.findChild, NTree.findChild.go]
  | cons s ss ih =>
    constructor
    · intro h
      by_cases hk : k < s
      · rw [findChild_cons_lt ss hk] at h; exact absurd h (by simp)
      · rw [findChild_cons_ge ss hk] at h
        simp only [Option.map_eq_none_iff] at h
        rw [ih] at h; simp only [List.sum_cons]; omega
    · intro hge
      simp only [List.sum_cons] at hge
      by_cases hk : k < s
      · omega
      · rw [findChild_cons_ge ss hk]
        simp only [Option.map_eq_none_iff]
        rw [ih]; omega

/-! ## toListChildren and findChild routing -/

/-- Core routing lemma: stated with ∀ so the induction hypothesis carries all conditions.
    `_hsize` is not needed in the `nil` branch; the leading underscore silences the linter. -/
private theorem toListChildren_findChild_eq_core {leafItems : α → List β}
    (cs : List (NTree α)) :
    ∀ (csz : List Nat) (k : Nat)
      (hlen : cs.length = csz.length)
      (_hsize : ∀ i (hi : i < cs.length),
        (toList leafItems (cs.get ⟨i, hi⟩)).length = csz.get ⟨i, hlen ▸ hi⟩),
    (toListChildren leafItems cs)[k]? =
    match NTree.findChild csz k with
    | none => none
    | some (i, lk) =>
      match cs[i]? with
      | none => none
      | some c => (toList leafItems c)[lk]? := by
  induction cs with
  | nil =>
    intro csz k hlen _
    rcases csz with _ | ⟨_, _⟩
    · simp [NTree.findChild, NTree.findChild.go]
    · simp at hlen
  | cons c cs' ih_list =>
    intro csz k hlen hsize
    rcases csz with _ | ⟨s, ss⟩
    · simp at hlen
    · have hlen' : cs'.length = ss.length := Nat.succ.inj hlen
      have hs : (toList leafItems c).length = s := by
        have := hsize 0 (Nat.zero_lt_succ _); simpa using this
      have hsize' : ∀ i (hi : i < cs'.length),
          (toList leafItems (cs'.get ⟨i, hi⟩)).length = ss.get ⟨i, hlen' ▸ hi⟩ := by
        intro i hi
        have := hsize (i + 1) (Nat.succ_lt_succ hi); simpa using this
      simp only [toListChildren_cons]
      by_cases hk : k < s
      · -- head: index falls within first child's range
        rw [findChild_cons_lt ss hk]
        exact List.getElem?_append_left (by rw [hs]; exact hk)
      · -- tail: index falls in a later child
        rw [findChild_cons_ge ss (by omega)]
        rw [List.getElem?_append_right (by rw [hs]; omega)]
        rw [hs]
        rw [ih_list ss (k - s) hlen' hsize']
        cases h : NTree.findChild ss (k - s) with
        | none => simp
        | some p =>
          simp only [Option.map_some]
          rcases p with ⟨i', lk'⟩
          simp only [List.getElem?_cons_succ]

theorem toListChildren_findChild_eq {leafItems : α → List β}
    {cs : List (NTree α)} {csz : List Nat}
    (hlen : cs.length = csz.length)
    (hsize : ∀ i (hi : i < cs.length),
      (toList leafItems (cs.get ⟨i, hi⟩)).length = csz.get ⟨i, hlen ▸ hi⟩)
    (k : Nat) :
    (toListChildren leafItems cs)[k]? =
    match NTree.findChild csz k with
    | none => none
    | some (i, lk) =>
      match cs[i]? with
      | none => none
      | some c => (toList leafItems c)[lk]? :=
  toListChildren_findChild_eq_core cs csz k hlen hsize

/-! ## get? specification -/

/-- `getAt? leafGet cs i lk` equals indexing into `cs` at position `i` then calling `get?`. -/
private theorem getAt?_spec {leafGet : Nat → α → Option β}
    (cs : List (NTree α)) (i lk : Nat) :
    getAt? leafGet cs i lk = (match cs[i]? with
      | none => none
      | some c => get? leafGet c lk) := by
  induction cs generalizing i with
  | nil => simp [NTree.getAt?]
  | cons c cs' ih =>
    cases i with
    | zero => simp [NTree.getAt?]
    | succ i' =>
      simp only [NTree.getAt?, List.getElem?_cons_succ]
      exact ih i'

/-! `get?` and `toList` indexing agree for well-formed trees.
    Uses mutual recursion with `get?_eq_children` since `NTree` is a nested inductive
    and `induction t` is unavailable. -/
mutual
  private theorem get?_eq_core {leafSize : α → Nat} {leafItems : α → List β}
      (hsize : ∀ p, (leafItems p).length = leafSize p)
      {leafGet : Nat → α → Option β}
      (hget : ∀ k p, leafGet k p = (leafItems p)[k]?)
      (t : NTree α) (hwf : wf leafSize t = true) (k : Nat) :
      get? leafGet t k = (toList leafItems t)[k]? := by
    cases t with
    | leaf p => simp [NTree.get?, hget]
    | branch cs csz tot =>
      rw [wf_branch_iff] at hwf
      obtain ⟨hlen, _, hwfc⟩ := hwf
      simp only [NTree.get?, toList_branch]
      have hsize_ok : ∀ i (hi : i < cs.length),
          (toList leafItems (cs.get ⟨i, hi⟩)).length = csz.get ⟨i, hlen ▸ hi⟩ := by
        intro i hi
        obtain ⟨hwf_i, hmeasure⟩ := wfChildren_get hwfc ⟨i, hi⟩
        rw [hmeasure]
        exact toList_length_eq_measure hsize hwf_i
      rw [toListChildren_findChild_eq hlen hsize_ok k]
      cases h : NTree.findChild csz k with
      | none => rfl
      | some p =>
        rcases p with ⟨i, lk⟩
        have hlt : i < cs.length := hlen ▸ findChild_lt_length h
        obtain ⟨hwf_i, _⟩ := wfChildren_get hwfc ⟨i, hlt⟩
        show getAt? leafGet cs i lk =
          match cs[i]? with | none => none | some c => (toList leafItems c)[lk]?
        rw [getAt?_spec cs i lk, List.getElem?_eq_getElem hlt]
        exact get?_eq_children hsize hget cs csz hwfc i hlt lk
  termination_by sizeOf t

  private theorem get?_eq_children {leafSize : α → Nat} {leafItems : α → List β}
      (hsize : ∀ p, (leafItems p).length = leafSize p)
      {leafGet : Nat → α → Option β}
      (hget : ∀ k p, leafGet k p = (leafItems p)[k]?)
      (cs : List (NTree α)) (csz : List Nat)
      (hwfc : wfChildren leafSize cs csz = true)
      (i : Nat) (hlt : i < cs.length) (lk : Nat) :
      get? leafGet (cs.get ⟨i, hlt⟩) lk = (toList leafItems (cs.get ⟨i, hlt⟩))[lk]? := by
    cases cs with
    | nil => exact absurd hlt (Nat.not_lt_zero _)
    | cons c cs' =>
      cases i with
      | zero =>
        -- (c :: cs').get ⟨0, hlt⟩ = c definitionally
        change get? leafGet c lk = (toList leafItems c)[lk]?
        rcases csz with _ | ⟨s, ss⟩
        · simp [NTree.wfChildren] at hwfc
        · rw [wfChildren_cons_iff] at hwfc
          obtain ⟨hcwf, _, _⟩ := hwfc
          exact get?_eq_core hsize hget c hcwf lk
      | succ i' =>
        -- (c :: cs').get ⟨i'+1, hlt⟩ = cs'.get ⟨i', hlt'⟩ definitionally
        have hlt' : i' < cs'.length := by simp only [List.length_cons] at hlt; omega
        change get? leafGet (cs'.get ⟨i', hlt'⟩) lk = (toList leafItems (cs'.get ⟨i', hlt'⟩))[lk]?
        rcases csz with _ | ⟨s, ss⟩
        · simp [NTree.wfChildren] at hwfc
        · rw [wfChildren_cons_iff] at hwfc
          obtain ⟨_, _, hwfc'⟩ := hwfc
          exact get?_eq_children hsize hget cs' ss hwfc' i' hlt' lk
  termination_by sizeOf cs
end

theorem get?_eq {leafSize : α → Nat} {leafItems : α → List β}
    (hsize : ∀ p, (leafItems p).length = leafSize p)
    {leafGet : Nat → α → Option β}
    (hget : ∀ k p, leafGet k p = (leafItems p)[k]?)
    {t : NTree α} (hwf : wf leafSize t = true) (k : Nat) :
    get? leafGet t k = (toList leafItems t)[k]? :=
  get?_eq_core hsize hget t hwf k

end Silmaril.Proofs.Prelude.NTree
