module

public import Silmaril.Proofs.SSA.OfferNI.Boundary
public import Silmaril.SSA.RoundNames.PayloadSwap.Thms

/-! The second test edits external, formula-flexible holdings only. -/

@[expose] public section

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w v a : A} {T U : Table A} {i : Slot A} {Q : Std.Fml A} {r : Payload A} {K : Set (Slot A)}

omit [DecidableEq A] [Infinite A] in
theorem written (b : Bool) (hit : Holds T i Q r) : i ∈ writers b K T ↔ i ∈ K := by
  have ex : ∃ Q r, Holds T i Q r := ⟨_, _, hit⟩
  simp only [writers, Set.mem_ofPred_eq, ex, true_and, not_true_eq_false, false_and, or_false]

omit [DecidableEq A] [Infinite A] in
theorem vacant (b : Bool) (off : ¬ ∃ Q r, Holds T i Q r) : i ∈ writers b K T ↔ b = true := by
  simp only [writers, Set.mem_ofPred_eq, off, false_and, not_false_eq_true, true_and, false_or]

noncomputable def clean (w v : A) (Q : Std.Fml A) (r : Payload A) : Payload A :=
  if w ∈ supp Q then r else replace w v r

noncomputable def mark (w v : A) (K : Set (Slot A)) (i : Slot A) (Q : Std.Fml A) (r : Payload A) :=
  @ite _ (i ∈ K) (Classical.propDecidable _) r (clean w v Q r)

theorem clean_spec (sat : r ∈ Q.sem) (fresh : v ∉ supp r) :
    SameLayout r (clean w v Q r) ∧ clean w v Q r ∈ Q.sem ∧ Safe w Q (clean w v Q r) := by
  by_cases off : w ∈ supp Q
  · rw [clean, ite_eq_left off]; exact ⟨⟨rfl, rfl⟩, sat, fun h => (h off).elim⟩
  rw [clean, ite_eq_right off]
  obtain ⟨same, ok, avoid⟩ := replace_spec sat (fun _ => ⟨off, fresh⟩)
  exact ⟨same, ok, fun _ => avoid⟩

theorem kept (ok : i ∉ K → w ∉ supp Q → w ∉ supp r) : mark w v K i Q r = r := by
  classical
  unfold mark clean replace
  split_ifs with a b c <;> first | rfl | exact (ok a b c).elim

noncomputable def lock (w v : A) (K : Set (Slot A)) (a : A) :
    Std.Fml A × LockE (Payload A) → Std.Fml A × LockE (Payload A)
  | (Q, .held) => (Q, .held)
  | (Q, .free p) => (Q, .free (mark w v K (.lock a) Q p))

noncomputable def thread (w v : A) (K : Set (Slot A)) (a : A) :
    Std.Fml A × ThrE (Payload A) → Std.Fml A × ThrE (Payload A)
  | (Q, .running) => (Q, .running)
  | (Q, .stopped p) => (Q, .stopped (mark w v K (.ent a) Q p))

structure Edit (w v : A) (K : Set (Slot A)) (T U : Table A) : Prop where
  lk : ∀ a, U.lk.val a = (T.lk.val a).map (lock w v K a)
  th : ∀ a, U.th.val a = (T.th.val a).map (thread w v K a)

theorem Edit.stay (h : Edit w v K T U) (b : Bool) : Edit w v (writers b K T) T U := by
  classical
  constructor
  · intro a
    rw [h.lk]
    cases eq : T.lk.val a with
    | none => rfl
    | some e =>
      rcases e with ⟨Q, r | _⟩
      · simp [lock, mark, written (i := .lock a) b eq]
      · rfl
  · intro a
    rw [h.th]
    cases eq : T.th.val a with
    | none => rfl
    | some e =>
      rcases e with ⟨Q, _ | r⟩
      · rfl
      · simp [thread, mark, written (i := .ent a) b eq]

theorem Edit.lkIns (h : Edit w v K T U) (a : A) (e) :
    Edit w v K (T.lkIns a e) (U.lkIns a (lock w v K a e)) := by
  refine ⟨fun n => ?_, h.th⟩
  by_cases eq : n = a <;> simp [Tbl.lkIns, eq, h.lk]

theorem Edit.thIns (h : Edit w v K T U) (a : A) (e) :
    Edit w v K (T.thIns a e) (U.thIns a (thread w v K a e)) := by
  refine ⟨h.lk, fun n => ?_⟩
  by_cases eq : n = a <;> simp [Tbl.thIns, eq, h.th]

theorem Edit.lkDel (h : Edit w v K T U) (a : A) : Edit w v K (T.lkDel a) (U.lkDel a) := by
  refine ⟨fun n => ?_, h.th⟩
  by_cases eq : n = a <;> simp [Tbl.lkDel, eq, h.lk]

theorem Edit.thDel (h : Edit w v K T U) (a : A) : Edit w v K (T.thDel a) (U.thDel a) := by
  refine ⟨h.lk, fun n => ?_⟩
  by_cases eq : n = a <;> simp [Tbl.thDel, eq, h.th]

theorem Edit.deposit (h : Edit w v K T U) (b : Bool) (off : ¬ ∃ Q r, Holds T (.lock a) Q r) :
    Edit w v (writers b K T) (T.lkIns a (Q, .free r))
      (U.lkIns a (Q, .free (if b then r else clean w v Q r))) := by
  simpa [lock, mark, vacant b off] using (h.stay b).lkIns a (Q, .free r)

theorem Edit.stop (h : Edit w v K T U) (b : Bool) (run : T.th.val a = some (Q, .running)) :
    Edit w v (writers b K T) (T.thIns a (Q, .stopped r))
      (U.thIns a (Q, .stopped (if b then r else clean w v Q r))) := by
  have off : ¬ ∃ Q r, Holds T (.ent a) Q r := by dsimp only [Holds]; simp [run]
  simpa [thread, mark, vacant b off] using (h.stay b).thIns a (Q, .stopped r)

theorem held_bound {D : Finset A} (h : Supports (↑D : Set A) T) (hit : Holds T i Q r) :
    supp r ⊆ D := by
  cases i with
  | ent _ => exact ThrE.supp_of_stopped (Tbl.supports_th h hit).2.2
  | lock _ => exact LockE.supp_of_free (Tbl.supports_lk h hit).2.2
  | _ => cases hit

private theorem change_mark (good : T.Good Std.Fml.sem) {D : Finset A}
    (bound : Supports (↑D : Set A) T) (fresh : v ∉ D) (hit : Holds T i Q r) :
    mark w v K i Q r = r ∨ w ∈ supp r ∧ SameLayout r (mark w v K i Q r) ∧ mark w v K i Q r ∈ Q.sem := by
  classical
  by_cases h : i ∈ K ∨ w ∉ supp r
  · left; exact kept (fun off _ => h.resolve_left off)
  push Not at h
  rw [mark, ite_eq_right h.1]
  obtain ⟨shape, sat, _⟩ := clean_spec (w := w) (holds_good good hit) (fun hv => fresh (held_bound bound hit hv))
  exact .inr ⟨h.2, shape, sat⟩

theorem Edit.patch (edit : Edit w v K T U) (good : T.Good Std.Fml.sem) {D : Finset A}
    (bound : Supports (↑D : Set A) T) (fresh : v ∉ D) : Patch Std.Fml.sem w Set.univ T U := by
  constructor
  · intro a
    rw [edit.lk]
    cases hit : T.lk.val a with
    | none => left; rfl
    | some e =>
      rcases e with ⟨Q, r | _⟩
      · rcases change_mark (w := w) (K := K) good bound fresh (i := .lock a) hit with same | changed
        · left; simp [lock, same]
        · exact .inr ⟨_, _, _, rfl, rfl, Set.mem_univ _, changed⟩
      · left; rfl
  · intro a
    rw [edit.th]
    cases hit : T.th.val a with
    | none => left; rfl
    | some e =>
      rcases e with ⟨Q, _ | r⟩
      · left; rfl
      · rcases change_mark (w := w) (K := K) good bound fresh (i := .ent a) hit with same | changed
        · left; simp [thread, same]
        · exact .inr ⟨_, _, _, rfl, rfl, Set.mem_univ _, changed⟩

theorem initial (good : T.Good Std.Fml.sem) {D : Finset A} (bound : Supports (↑D : Set A) T)
    (fresh : v ∉ D) : ∃ U, Edit w v ∅ T U ∧ Clear w U ∧ Supports (↑(insert v D) : Set A) U := by
  classical
  let I := (sources w T).filter fun i => ∃ Q r, Holds T i Q r ∧ w ∉ supp Q
  have chosen {i Q r} (hit : Holds T i Q r) : atSlot w v I i r = clean w v Q r := by
    by_cases rigid : w ∈ supp Q
    · have no : i ∉ I := by
        intro h
        obtain ⟨_, _, other, off⟩ := (Finset.mem_filter.mp h).2
        cases i <;> dsimp only [Holds] at hit other <;> simp_all
      simp [atSlot, no, clean, rigid]
    by_cases has : w ∈ supp r
    · have yes : i ∈ I := Finset.mem_filter.mpr ⟨mem_sources.mpr ⟨_, _, hit, has⟩, _, _, hit, rigid⟩
      simp [atSlot, yes, clean, rigid]
    · simp [atSlot, clean, replace, has, rigid]
  refine ⟨table w v I T, ?_, ?_, supported (bound.mono (by simp)) (by simp)⟩
  · constructor
    · intro a
      cases hit : T.lk.val a with
      | none => simp [table, mapEntries, hit]
      | some e =>
        rcases e with ⟨Q, r | _⟩
        · simp [table, mapEntries, hit, lock, mark, chosen (i := .lock a) hit]
        · simp [table, mapEntries, hit, lock]
    · intro a
      cases hit : T.th.val a with
      | none => simp [table, mapEntries, hit]
      | some e =>
        rcases e with ⟨Q, _ | r⟩
        · simp [table, mapEntries, hit, thread]
        · simp [table, mapEntries, hit, thread, mark, chosen (i := .ent a) hit]
  · intro i Q r here
    obtain ⟨p, hit, rfl⟩ := holds_table.mp here
    rw [chosen hit]
    exact (clean_spec (holds_good good hit) (fun hv => fresh (held_bound bound hit hv))).2.2

end SSA.Pool.OfferNI.Proofs
