module

public import Silmaril.SSA.MemoryDialects.Race.Defs

/-! Correctness of the race check and of exclusive causal transfers. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects

variable {V : Type}

private theorem spread_mem (seen : List Holder) (t : Nat) (op : Sync) (h : Holder) :
    h ∈ spread seen t op ↔ h ∈ seen ∨ ∃ x ∈ seen, op.link t = some (x, h) := by
  unfold spread
  cases op.link t with
  | none => simp
  | some pair =>
    obtain ⟨src, dst⟩ := pair
    by_cases hs : src ∈ seen <;> simp [hs, or_comm, eq_comm]

private theorem advance_mem (seen : List Holder) (es : List (Event V)) (h : Holder) :
    h ∈ es.foldl advance seen ↔ ∃ x ∈ seen, Flows x es h := by
  induction es generalizing seen with
  | nil =>
    constructor
    · exact fun hx => ⟨h, hx, .nil⟩
    · rintro ⟨_, hx, path⟩
      cases path
      exact hx
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨x, hx, path⟩
      cases e with
      | cell => exact ⟨x, hx, .stay _ path⟩
      | sync t op =>
        rcases (spread_mem seen t op x).mp hx with hx | ⟨y, hy, link⟩
        · exact ⟨x, hx, .stay _ path⟩
        · exact ⟨y, hy, .cross link path⟩
    · rintro ⟨x, hx, path⟩
      cases path with
      | stay _ tail =>
        refine ⟨x, ?_, tail⟩
        cases e with
        | cell => exact hx
        | sync t op => exact (spread_mem seen t op x).mpr (.inl hx)
      | cross link tail =>
        exact ⟨_, (spread_mem seen _ _ _).mpr (.inr ⟨x, hx, link⟩), tail⟩

theorem flows_iff (src dst : Holder) (es : List (Event V)) :
    Flows src es dst ↔ dst ∈ es.foldl advance [src] := by
  simp [advance_mem]

private theorem ordered_iff (p : RacePolicy) (a : Nat) (w : Bool)
    (seen : List Holder) (es : List (Event V)) :
    ordered p a w seen es ↔
      ∀ mid post u j, es = mid ++ .cell u a j :: post → j.ordinary → p.clash w j.writes →
        Holder.thread u ∈ mid.foldl advance seen := by
  constructor
  · intro ok mid post u j he plain clash
    subst es
    induction mid generalizing seen with
    | nil =>
      simp only [List.nil_append, ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.1 trivial plain clash
    | cons e mid ih =>
      rw [List.foldl_cons]
      apply ih
      cases e with
      | cell =>
        simp only [List.cons_append, ordered, Bool.and_eq_true] at ok
        exact ok.2
      | sync => exact ok
  · intro ok
    induction es generalizing seen with
    | nil => rfl
    | cons e es ih =>
      have tail : ordered p a w (advance seen e) es :=
        ih _ (fun mid post u j he => ok (e :: mid) post u j (by rw [he]; rfl))
      cases e with
      | sync => exact tail
      | cell t b k =>
        simp only [ordered, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, tail⟩
        rintro rfl plain clash
        exact ok [] es t k rfl plain clash

theorem raceFree_iff (p : RacePolicy) (es : List (Event V)) :
    raceFree p es ↔ ¬ Race p es := by
  constructor
  · rintro ok ⟨pre, mid, post, t, u, a, k, j, rfl, pk, pj, clash, bad⟩
    induction pre with
    | nil =>
      simp only [List.nil_append, raceFree, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact bad ((flows_iff _ _ _).mpr ((ordered_iff ..).mp (ok.1 pk) mid post u j rfl pj clash))
    | cons e pre ih =>
      apply ih
      cases e with
      | sync => exact ok
      | cell =>
        simp only [List.cons_append, raceFree, Bool.and_eq_true, decide_eq_true_eq] at ok
        exact ok.2
  · intro ok
    induction es with
    | nil => rfl
    | cons e es ih =>
      have tail : raceFree p es := ih (by
        rintro ⟨pre, mid, post, t, u, a, k, j, rfl, pk, pj, clash, bad⟩
        exact ok ⟨e :: pre, mid, post, t, u, a, k, j, rfl, pk, pj, clash, bad⟩)
      cases e with
      | sync => exact tail
      | cell t a k =>
        simp only [raceFree, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun pk => (ordered_iff ..).mpr ?_, tail⟩
        intro mid post u j he plain clash
        apply (flows_iff _ _ _).mp
        by_contra bad
        exact ok ⟨[], mid, post, t, u, a, k, j, by rw [he]; rfl, pk, plain, clash, bad⟩

theorem race_append {p : RacePolicy} {es : List (Event V)} (bad : Race p es)
    (tail : List (Event V)) : Race p (es ++ tail) := by
  obtain ⟨pre, mid, post, t, u, a, k, j, rfl, pk, pj, clash, unordered⟩ := bad
  exact ⟨pre, mid, post ++ tail, t, u, a, k, j, by simp [List.append_assoc], pk, pj, clash, unordered⟩

theorem writes_subset {es : List (Event V)} (bad : Race .writes es) :
    Race .conflicts es := by
  obtain ⟨pre, mid, post, t, u, a, k, j, he, pk, pj, clash, unordered⟩ := bad
  simp only [RacePolicy.clash, Bool.and_eq_true] at clash
  exact ⟨pre, mid, post, t, u, a, k, j, he, pk, pj, by simp [RacePolicy.clash, clash.1], unordered⟩

private theorem owned_ordered {o o' : Owners} {es : List (Event V)} (proof : Owns o es o')
    (p : RacePolicy) (a : Nat) (w : Bool) (seen : List Holder) (known : o a ∈ seen) :
    ordered p a w seen es := by
  induction proof generalizing seen with
  | nil => rfl
  | cell own _ ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun eq _ _ => by rw [eq, own] at known; exact known, ih seen known⟩
  | sync move _ ih =>
    apply ih
    apply (spread_mem ..).mpr
    rcases move a with eq | link
    · exact .inl (eq ▸ known)
    · exact .inr ⟨_, known, link⟩

theorem owned_raceFree {o o' : Owners} {es : List (Event V)} (proof : Owns o es o')
    (p : RacePolicy) : raceFree p es := by
  induction proof with
  | nil => rfl
  | cell own tail ih =>
    simp only [raceFree, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun _ => owned_ordered tail _ _ _ _ (by simp [own]), ih⟩
  | sync _ _ ih => exact ih

variable {S O : Type} {m : Semantics.Operational.Labelled S (Event V) O}
  {p : RacePolicy} {s s' : S} {es : List (Event V)}

theorem checked_ok_iff :
    checked m p s es (.ok s') ↔ m.Path s es s' ∧ ¬ Race p es := by
  by_cases h : raceFree p es <;> simp [checked, ← raceFree_iff, h]

theorem checked_ub_iff :
    checked m p s es .ub ↔ (∃ last, m.Path s es last) ∧ Race p es := by
  by_cases h : Race p es <;> simp [checked, raceFree_iff, h]

end Silmaril.Proofs.SSA.MemoryDialects
