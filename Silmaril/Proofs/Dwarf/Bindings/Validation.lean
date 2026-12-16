module
public import Silmaril.Dwarf.Bindings.Defs

public section
namespace Silmaril.Proofs.Dwarf.Bindings
open Silmaril.Dwarf.Bindings

theorem covers_of_fits {child parent : Ranges} {pc : Nat}
    (fits : child.Fits parent) (h : child.Covers pc) : parent.Covers pc := by
  obtain ⟨s, hs, lo, hi⟩ := h
  rcases fits s hs with empty | ⟨t, ht, left, right⟩
  · omega
  · exact ⟨t, ht, Nat.le_trans left lo, Nat.lt_of_lt_of_le hi right⟩

theorem active_of_covers {s : Scope} {pc : Nat} (valid : s.Valid)
    (h : s.code.Covers pc) : s.Active pc := by
  have path : ∃ ps, s.path = s :: ps := by cases s <;> exact ⟨_, rfl⟩
  obtain ⟨ps, eq⟩ := path
  have nested := valid.2
  rw [eq, List.pairwise_cons] at nested
  intro t ht
  rw [eq, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact h
  · exact covers_of_fits (nested.1 t ht).2 h

variable {α β : Type}

theorem consistent_nodup {xs : List α} {id : α → DieId} {owner : α → Scope}
    (h : Consistent xs id owner) : xs.Nodup :=
  List.Pairwise.imp (fun hxy eq => hxy.1 (congrArg id eq)) h

private theorem filter_unique (xs : List α) (nd : xs.Nodup)
    (p : α → Prop) [DecidablePred p] (x : α) :
    xs.filter (fun y => decide (p y)) = [x] ↔ Unique xs p x := by
  let ys := xs.filter (fun y => decide (p y))
  have mem (y) : y ∈ ys ↔ y ∈ xs ∧ p y := by simp [ys]
  have nodup : ys.Nodup := List.Pairwise.sublist List.filter_sublist nd
  change ys = [x] ↔ _
  constructor
  · intro e
    obtain ⟨hx, hp⟩ := (mem x).mp (by simp [e])
    refine ⟨hx, hp, fun y hy hpy => ?_⟩
    simpa [e] using (mem y).mpr ⟨hy, hpy⟩
  · rintro ⟨hx, hp, unique⟩
    have present := (mem x).mpr ⟨hx, hp⟩
    have onlyX (y) (hy : y ∈ ys) : y = x := unique y ((mem y).mp hy).1 ((mem y).mp hy).2
    cases e : ys with
    | nil => simp [e] at present
    | cons y rest =>
      have eq := onlyX y (by simp [e])
      cases rest with
      | nil => simp [eq]
      | cons z zs =>
        have eq' := onlyX z (by simp [e])
        simp [e, eq, eq'] at nodup

theorem select_iff (rows : Result (List α)) (valid : List α → Prop) [DecidablePred valid]
    (hit : α → Prop) [DecidablePred hit] (nd : ∀ xs, valid xs → xs.Nodup) (x : α) :
    select rows valid hit = .ok x ↔ ∃ xs, rows = .ok xs ∧ valid xs ∧ Unique xs hit x := by
  cases rows with
  | error e => simp [select, bind, Except.bind]
  | ok xs =>
    by_cases h : valid xs
    · simp [select, h, bind, Except.bind, ← filter_unique xs (nd xs h) hit x]
      split <;> simp [*, pure, Except.pure, throw]
      exact ‹∀ y, _ ≠ [y]› x
    · simp [select, h, bind, Except.bind, throw]

theorem select_ambiguous (xs : List α) (valid : List α → Prop) [DecidablePred valid]
    (p : α → Prop) [DecidablePred p] (h : valid xs) (nd : xs.Nodup) :
    select (.ok xs) valid p = .error .ambiguous ↔
      ∃ x ∈ xs, ∃ y ∈ xs, p x ∧ p y ∧ x ≠ y := by
  let ys := xs.filter (fun x => decide (p x))
  have mem (y) : y ∈ ys ↔ y ∈ xs ∧ p y := by simp [ys]
  have nodup : ys.Nodup := List.Pairwise.sublist List.filter_sublist nd
  have members : (∃ x ∈ xs, ∃ y ∈ xs, p x ∧ p y ∧ x ≠ y) ↔
      ∃ x ∈ ys, ∃ y ∈ ys, x ≠ y := by
    simp only [mem]
    grind
  rw [members]
  simp only [select, bind, Except.bind, h, not_true_eq_false, ↓reduceIte]
  change (match (generalizing := false) ys with
    | [] => Except.error Problem.absent
    | [x] => pure x
    | _ => Except.error Problem.ambiguous) = (.error .ambiguous : Result α) ↔ _
  cases e : ys with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil => simp [pure, Except.pure]
    | cons y zs =>
      rw [e, List.nodup_cons] at nodup
      exact ⟨fun _ => ⟨x, by simp, y, by simp, fun eq => nodup.1 (by simp [eq])⟩, fun _ => rfl⟩

theorem lookup_iff (rows : Result (List Binding)) (pc : Nat) (key : Key) (b : Binding) :
    lookup rows pc key = .ok b ↔
      ∃ xs, rows = .ok xs ∧ ValidBindings xs ∧ Unique xs (Binding.Matches pc key) b :=
  select_iff rows ValidBindings _ (fun _ h => consistent_nodup h.2) b

theorem lookup_active {rows : Result (List Binding)} {pc : Nat} {key : Key} {b : Binding}
    (h : lookup rows pc key = .ok b) : b.owner.Active pc := by
  obtain ⟨xs, _, valid, hb, hit, _⟩ := (lookup_iff ..).mp h
  have v := valid.1 b hb
  exact active_of_covers v.1 (covers_of_fits v.2.2.2.2 hit.2)

theorem compare_iff [DecidableEq α] (claim truth : Result α) :
    compareWith claim truth = .ok () ↔ ∃ v, claim = .ok v ∧ truth = .ok v := by
  cases claim <;> cases truth <;> simp [compareWith, bind, Except.bind, pure, Except.pure, throw]
  grind

theorem bind_ok (r : Result α) (f : α → Result β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

theorem validate_iff [DecidableEq α] (rows : Result (List Binding)) (pc : Nat) (key : Key)
    (recover : Binding → Result α) (truth : Result (Observation α)) :
    validate rows pc key recover truth = .ok () ↔ Correct rows pc key recover truth := by
  simp only [validate, bind_ok, compare_iff, Except.ok.injEq, exists_eq_left']
  constructor
  · rintro ⟨b, found, v, hv, ht⟩
    obtain ⟨xs, hr, valid, unique⟩ := (lookup_iff ..).mp found
    exact ⟨xs, b, v, hr, valid, unique, lookup_active found, hv, ht⟩
  · rintro ⟨xs, b, v, hr, valid, unique, _, hv, ht⟩
    exact ⟨b, (lookup_iff ..).mpr ⟨xs, hr, valid, unique⟩, v, hv, ht⟩

theorem lookupCall_iff (rows : Result (List CallSite)) (key : CallKey) (s : CallSite) :
    lookupCall rows key = .ok s ↔
      ∃ xs, rows = .ok xs ∧ ValidCalls xs ∧ Unique xs (fun c => key.matches c = true) s :=
  select_iff rows ValidCalls _ (fun _ h => consistent_nodup h.2) s

theorem call_active {rows : Result (List CallSite)} {pc : Nat} {s : CallSite}
    (h : lookupCall rows (.instruction pc) = .ok s) : s.owner.Active pc := by
  obtain ⟨xs, _, valid, hs, hit, _⟩ := (lookupCall_iff ..).mp h
  have eq : s.callPc = some pc := of_decide_eq_true hit
  have v := valid.1 s hs
  exact active_of_covers v.1 (v.2.2 pc (by simp [eq]))

theorem validateCall_iff (rows : Result (List CallSite)) (key : CallKey)
    (truth : Result CallObservation) :
    validateCall rows key truth = .ok () ↔ CorrectCall rows key truth := by
  simp only [validateCall, bind_ok, lookupCall_iff]
  constructor
  · rintro ⟨site, ⟨xs, hr, valid, unique⟩, h⟩
    cases e : site.origin <;> simp [e, compare_iff, throw] at h
    exact ⟨xs, site, _, hr, valid, unique, e, h⟩
  · rintro ⟨xs, site, target, hr, valid, unique, e, h⟩
    exact ⟨site, ⟨xs, hr, valid, unique⟩, by simp [e, compare_iff, h]⟩

theorem resolve_iff (c : Coordinates) (policy : FilePolicy) (files : Nat → Result α)
    (withColumn : Bool) (p : SourcePoint α) :
    c.resolve policy files withColumn = .ok p ↔ c.Denotes policy files withColumn p := by
  cases hf : c.file with
  | none => simp [Coordinates.resolve, Coordinates.Denotes, hf, throw]
  | some n =>
    cases p
    cases policy <;> cases withColumn <;> cases e : files n <;>
      simp [Coordinates.resolve, Coordinates.Denotes, hf, e, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] <;> grind

end Silmaril.Proofs.Dwarf.Bindings
end
