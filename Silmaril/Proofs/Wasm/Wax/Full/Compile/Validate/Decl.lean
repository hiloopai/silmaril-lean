module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Body.Thms

public section

/-! # Declarative typing: soundness and completeness of the straight-line checker -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-! ## Stack representation -/

theorem vals_snoc (xs : List BValType) (t : BValType) : vals (xs ++ [t]) = .val t :: vals xs := by
  simp [vals]

theorem vals_append (xs ys : List BValType) : vals (xs ++ ys) = vals ys ++ vals xs := by
  simp [vals]

theorem vals_inj {xs ys : List BValType} (h : vals xs = vals ys) : xs = ys := by
  have h' : xs.reverse.map Opd.val = ys.reverse.map Opd.val := h
  have := List.map_inj_right (f := Opd.val) (fun a b (e : Opd.val a = Opd.val b) => by
    cases e; rfl) |>.mp h'
  simpa using this

theorem stOf_inj {xs ys : List BValType} {ι ι' : Init} (h : stOf xs ι = stOf ys ι') :
    xs = ys ∧ ι = ι' := by
  simp only [stOf, St.mk.injEq] at h
  exact ⟨vals_inj h.1, h.2.2⟩

theorem push_stOf (xs ts : List BValType) (ι : Init) : (stOf xs ι).push ts = stOf (xs ++ ts) ι := by
  simp [St.push, stOf, vals]

/-- The last element of a list, split off. -/
theorem eq_nil_or_snoc (xs : List BValType) : xs = [] ∨ ∃ pre u, xs = pre ++ [u] := by
  rcases h : xs.reverse with _ | ⟨u, r⟩
  · exact .inl (List.reverse_eq_nil_iff.mp h)
  · exact .inr ⟨r.reverse, u, by rw [← List.reverse_reverse xs, h]; simp⟩

theorem pop_stOf_snoc (xs : List BValType) (t : BValType) (ι : Init) :
    (stOf (xs ++ [t]) ι).pop = .ok (.val t, stOf xs ι) := by
  simp [St.pop, stOf, vals_snoc]

theorem pop_stOf_nil (ι : Init) : ∃ e, (stOf [] ι).pop = .error e := by
  simp [St.pop, stOf, vals, bad]

/-! ## Popping, soundly -/

theorem popT_sound {C : Ctx} {t : BValType} {xs : List BValType} {ι : Init} {s : St}
    (h : C.popT t (stOf xs ι) = .ok s) :
    ∃ pre u, xs = pre ++ [u] ∧ C.sub u t = true ∧ s = stOf pre ι := by
  rcases eq_nil_or_snoc xs with rfl | ⟨pre, u, rfl⟩
  · obtain ⟨e, he⟩ := pop_stOf_nil ι
    simp [Ctx.popT, he] at h
    cases h
  · simp only [Ctx.popT, pop_stOf_snoc, bind, Except.bind] at h
    split at h
    · exact ⟨pre, u, rfl, by assumption, by cases h; rfl⟩
    · cases h

theorem popTs_cons (C : Ctx) (t : BValType) (ts : List BValType) (s : St) :
    C.popTs (t :: ts) s = (C.popTs ts s >>= C.popT t) := rfl

theorem popTs_sound {C : Ctx} {ts : List BValType} {xs : List BValType} {ι : Init} {s : St}
    (h : C.popTs ts (stOf xs ι) = .ok s) :
    ∃ pre a', xs = pre ++ a' ∧ C.subs a' ts = true ∧ s = stOf pre ι := by
  induction ts generalizing s with
  | nil => exact ⟨xs, [], by simp, rfl, by cases h; rfl⟩
  | cons t ts ih =>
    rw [popTs_cons] at h
    cases h₁ : C.popTs ts (stOf xs ι) with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₁ =>
      simp only [h₁, bind, Except.bind] at h
      obtain ⟨pre₁, a₁, rfl, hs₁, rfl⟩ := ih h₁
      obtain ⟨pre, u, rfl, hu, rfl⟩ := popT_sound h
      exact ⟨pre, u :: a₁, by simp, by simp [Ctx.subs, hu, hs₁], rfl⟩

theorem subs_matchesL {C : Ctx} : ∀ {as bs : List BValType}, C.subs as bs = true → C.MatchesL as bs
  | [], [], _ => trivial
  | a :: as, b :: bs, h => by
    simp only [Ctx.subs, Bool.and_eq_true] at h
    exact ⟨.inr h.1, subs_matchesL h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Ctx.subs] at h

theorem apply_sound {C : Ctx} {sig : Sig} {xs : List BValType} {ι : Init} {s : St}
    (h : C.apply sig (stOf xs ι) = .ok s) :
    ∃ pre a', xs = pre ++ a' ∧ C.MatchesL a' sig.1 ∧ s = stOf (pre ++ sig.2) ι := by
  simp only [Ctx.apply, bind, Except.bind] at h
  cases h₁ : C.popTs sig.1 (stOf xs ι) with
  | error e => simp [h₁] at h
  | ok s₁ =>
    simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
    exact ⟨pre, a', rfl, subs_matchesL hs, by rw [← h, push_stOf]⟩

/-! ## One step -/

theorem matchesL_refl (C : Ctx) : ∀ xs : List BValType, C.MatchesL xs xs
  | [] => trivial
  | _ :: xs => ⟨.inl rfl, matchesL_refl C xs⟩

theorem matchesL_append {C : Ctx} : ∀ {a b c d : List BValType},
    C.MatchesL a b → C.MatchesL c d → C.MatchesL (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h₁, h₂⟩, h => ⟨h₁, matchesL_append h₂ h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

/-- The result of a sound step: the declarative instruction type, the matched operands and
the new state. -/
def StepT (C : Ctx) (ι : Init) (i : BInstr) (xs : List BValType) (s : St) : Prop :=
  ∃ pre a a' b ι', InstrT C ι i a b ι' ∧ C.MatchesL a' a ∧ xs = pre ++ a' ∧ s = stOf (pre ++ b) ι'

theorem step_sound_ext {C : Ctx} {i : BInstr} (he : inScope i = true) {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  rw [checkInstr_ext he] at h
  split at h
  · rename_i sig hsig
    obtain ⟨pre, a', rfl, hm, rfl⟩ := apply_sound h
    exact ⟨pre, sig.1, a', sig.2, ι, .ext (instrType?_eq_some_iff.mp hsig), hm, rfl, rfl⟩
  · cases h

theorem step_sound_plain {C : Ctx} {i : BInstr} (hp : plainScope i = true) {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  rw [checkInstr_plain hp] at h
  split at h
  · rename_i sig hsig
    obtain ⟨pre, a', rfl, hm, rfl⟩ := apply_sound h
    exact ⟨pre, sig.1, a', sig.2, ι, .plain hp hsig, hm, rfl, rfl⟩
  · cases h

theorem step_sound_nop {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .nop = .ok s) : StepT C ι .nop xs s := by
  simp only [checkInstr, checkFlat, pure, Except.pure, Except.ok.injEq] at h
  exact ⟨xs, [], [], [], ι, .nop, trivial, by simp, by simp [h]⟩

theorem step_sound_drop {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .drop = .ok s) : StepT C ι .drop xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind, pure, Except.pure] at h
  rcases eq_nil_or_snoc xs with rfl | ⟨pre, u, rfl⟩
  · obtain ⟨e, he⟩ := pop_stOf_nil ι
    rw [he] at h; cases h
  · rw [pop_stOf_snoc] at h
    cases h
    exact ⟨pre, [u], [u], [], ι, .drop u, matchesL_refl C _, rfl, by simp⟩

theorem step_sound_localGet {C : Ctx} {x : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.localGet x) = .ok s) : StepT C ι (.localGet x) xs s := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      cases h
      refine ⟨xs, [], [], [t], ι, .localGet ht ?_, trivial, by simp, push_stOf _ _ _⟩
      simp only [stOf, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact .inl hc
      · right; cases e : ι[x]? <;> simp_all
    · cases h
  · cases h

theorem step_sound_localSet {C : Ctx} {x : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.localSet x) = .ok s) : StepT C ι (.localSet x) xs s := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    cases h₁ : C.popT t (stOf xs ι) with
    | error e => simp [h₁] at h
    | ok s₁ =>
      simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨pre, u, rfl, hu, rfl⟩ := popT_sound h₁
      exact ⟨pre, [t], [u], [], _, .localSet ht, ⟨.inr hu, trivial⟩, rfl, by simp [← h, stOf]⟩
  · cases h

theorem step_sound_localTee {C : Ctx} {x : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.localTee x) = .ok s) : StepT C ι (.localTee x) xs s := by
  simp only [checkInstr, checkFlat] at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    cases h₁ : C.popT t (stOf xs ι) with
    | error e => simp [h₁] at h
    | ok s₁ =>
      simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨pre, u, rfl, hu, rfl⟩ := popT_sound h₁
      exact ⟨pre, [t], [u], [t], _, .localTee ht, ⟨.inr hu, trivial⟩, rfl,
        by simp [← h, stOf, St.push, vals]⟩
  · cases h

theorem step_sound_brIf {C : Ctx} {l : Nat} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.brIf l) = .ok s) : StepT C ι (.brIf l) xs s := by
  simp only [checkInstr, checkFlat, Ctx.label, bind, Except.bind] at h
  cases hL : C.labels[l]? with
  | none => simp [hL, bad] at h
  | some L =>
    simp only [hL, pure, Except.pure] at h
    cases h₁ : C.popT .i32 (stOf xs ι) with
    | error e => simp [h₁] at h
    | ok s₁ =>
      simp only [h₁] at h
      obtain ⟨pre₁, c, rfl, hc, rfl⟩ := popT_sound h₁
      cases h₂ : C.popTs L (stOf pre₁ ι) with
      | error e => simp [h₂] at h
      | ok s₂ =>
        simp only [h₂, Except.ok.injEq] at h
        obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₂
        exact ⟨pre, L ++ [.i32], a' ++ [c], L, ι, .brIf hL,
          matchesL_append (subs_matchesL hs) ⟨.inr hc, trivial⟩, by simp, by rw [← h, push_stOf]⟩

/-- Popping a reference from a reachable stack. -/
theorem popRef_sound {xs : List BValType} {ι : Init} {r : Option (RefType Nat)} {s : St}
    (h : (stOf xs ι).popRef = .ok (r, s)) :
    ∃ pre r', xs = pre ++ [.ref r'] ∧ r = some r' ∧ s = stOf pre ι := by
  simp only [St.popRef, bind, Except.bind] at h
  rcases eq_nil_or_snoc xs with rfl | ⟨pre, u, rfl⟩
  · obtain ⟨e, he⟩ := pop_stOf_nil ι
    rw [he] at h; cases h
  · rw [pop_stOf_snoc] at h
    cases u <;> simp [bad, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨pre, _, rfl, rfl, rfl⟩

theorem step_sound_refIsNull {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .refIsNull = .ok s) : StepT C ι .refIsNull xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : (stOf xs ι).popRef with
  | error e => simp [h₁] at h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨pre, r', rfl, rfl, rfl⟩ := popRef_sound h₁
    exact ⟨pre, [.ref r'], [.ref r'], [.i32], ι, .refIsNull r', matchesL_refl C _, rfl,
      by rw [← h, push_stOf]⟩

theorem step_sound_refAsNonNull {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) .refAsNonNull = .ok s) : StepT C ι .refAsNonNull xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : (stOf xs ι).popRef with
  | error e => simp [h₁] at h
  | ok p =>
    obtain ⟨r, s₁⟩ := p
    simp only [h₁, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨pre, r', rfl, rfl, rfl⟩ := popRef_sound h₁
    exact ⟨pre, [.ref r'], [.ref r'], [.ref ⟨false, r'.typ⟩], ι, .refAsNonNull r',
      matchesL_refl C _, rfl, by rw [← h]; exact push_stOf _ _ _⟩

theorem step_sound_select {C : Ctx} {xs : List BValType} {ι : Init} {s : St}
    (h : checkInstr C (stOf xs ι) (.select none) = .ok s) : StepT C ι (.select none) xs s := by
  simp only [checkInstr, checkFlat, bind, Except.bind] at h
  cases h₁ : C.popT .i32 (stOf xs ι) with
  | error e => simp [h₁] at h
  | ok s₁ =>
    simp only [h₁] at h
    obtain ⟨pre₁, c, rfl, hc, rfl⟩ := popT_sound h₁
    rcases eq_nil_or_snoc pre₁ with rfl | ⟨pre₂, t, rfl⟩
    · obtain ⟨e, he⟩ := pop_stOf_nil ι
      simp [he] at h
    · rw [pop_stOf_snoc] at h
      rcases eq_nil_or_snoc pre₂ with rfl | ⟨pre, u, rfl⟩
      · obtain ⟨e, he⟩ := pop_stOf_nil ι
        simp [he] at h
      · simp only [pop_stOf_snoc] at h
        split at h
        · rename_i hc'
          simp only [Bool.and_eq_true, beq_iff_eq] at hc'
          obtain ⟨hn, rfl⟩ := hc'
          simp only [pure, Except.pure, Except.ok.injEq] at h
          exact ⟨pre, [t, t, .i32], [t, t, c], [t], ι, .select t hn,
            ⟨.inl rfl, .inl rfl, .inr hc, trivial⟩, by simp, by rw [← h, push_stOf]⟩
        · cases h

theorem step_sound_selectT {C : Ctx} {ts : List BValType} {xs : List BValType} {ι : Init}
    {s : St} (h : checkInstr C (stOf xs ι) (.select (some ts)) = .ok s) :
    StepT C ι (.select (some ts)) xs s := by
  match ts with
  | [t] =>
    simp only [checkInstr, checkFlat, bind, Except.bind] at h
    by_cases hv : C.valOk t = true
    · simp only [hv, pure, Except.pure] at h
      cases h₁ : C.popT .i32 (stOf xs ι) with
      | error e => simp [h₁] at h
      | ok s₁ =>
        simp only [h₁] at h
        obtain ⟨pre₁, c, rfl, hc, rfl⟩ := popT_sound h₁
        cases h₂ : C.popT t (stOf pre₁ ι) with
        | error e => simp [h₂] at h
        | ok s₂ =>
          simp only [h₂] at h
          obtain ⟨pre₂, u₁, rfl, hu₁, rfl⟩ := popT_sound h₂
          cases h₃ : C.popT t (stOf pre₂ ι) with
          | error e => simp [h₃] at h
          | ok s₃ =>
            simp only [h₃, ite_true, Except.ok.injEq] at h
            obtain ⟨pre, u₂, rfl, hu₂, rfl⟩ := popT_sound h₃
            exact ⟨pre, [t, t, .i32], [u₂, u₁, c], [t], ι, .selectT t hv,
              ⟨.inr hu₂, .inr hu₁, .inr hc, trivial⟩, by simp, by rw [← h, push_stOf]⟩
    · simp [hv, bad] at h
  | [] => simp [checkInstr, checkFlat, bad] at h
  | _ :: _ :: _ => simp [checkInstr, checkFlat, bad] at h

theorem step_sound {C : Ctx} {i : BInstr} (hf : fragF1 i = true) {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  by_cases he : inScope i = true
  · exact step_sound_ext he h
  by_cases hp : plainScope i = true
  · exact step_sound_plain hp h
  cases i <;> simp [fragF1, fragF0, he, hp] at hf <;>
    first
    | exact step_sound_nop h | exact step_sound_drop h | exact step_sound_localGet h
    | exact step_sound_localSet h | exact step_sound_localTee h | exact step_sound_brIf h
    | exact step_sound_refIsNull h | exact step_sound_refAsNonNull h
    | exact step_sound_select h | exact step_sound_selectT h
    | (rename_i o; cases o
       · exact step_sound_select h
       · exact step_sound_selectT h)

/-! ## Sequences -/

theorem checkSeq_cons (C : Ctx) (s : St) (i : BInstr) (is : List BInstr) :
    checkSeq C s (i :: is) = (checkInstr C s i >>= fun s' => checkSeq C s' is) := by
  rw [checkSeq]

/-- **Soundness** on the straight-line fragment `fragF1`: if the checker accepts `is` from
the reachable stack `xs`, it ends in a reachable stack `ys`, and `is` has type
`xs → ys` declaratively. -/
theorem checkSeq_sound {C : Ctx} {is : List BInstr} (hf : ∀ i ∈ is, fragF1 i = true)
    {xs : List BValType} {ι : Init} {s : St} (h : checkSeq C (stOf xs ι) is = .ok s) :
    ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι is xs ys ι' := by
  induction is generalizing xs ι s with
  | nil =>
    rw [checkSeq] at h; cases h
    exact ⟨xs, ι, rfl, .nil⟩
  | cons i is ih =>
    rw [checkSeq_cons] at h
    cases h₁ : checkInstr C (stOf xs ι) i with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₁ =>
      simp only [h₁, bind, Except.bind] at h
      obtain ⟨pre, a, a', b, ι₁, hi, hm, rfl, rfl⟩ :=
        step_sound (hf i (List.mem_cons_self ..)) h₁
      obtain ⟨ys, ι', rfl, hr⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) h
      exact ⟨ys, ι', rfl, .cons hi hm hr⟩

/-! ## Completeness on `fragF0`, for a reflexive `C.sub` -/

theorem matchesL_snoc_inv {C : Ctx} : ∀ {a' L : List BValType} {t : BValType}, C.MatchesL a' (L ++ [t]) →
    ∃ a₀ c, a' = a₀ ++ [c] ∧ C.MatchesL a₀ L ∧ C.Matches c t
  | [c], [], _, ⟨h, _⟩ => ⟨[], c, rfl, trivial, h⟩
  | u :: a', _ :: L, _, ⟨hu, h⟩ => by
    obtain ⟨a₀, c, rfl, h₀, hc⟩ := matchesL_snoc_inv h
    exact ⟨u :: a₀, c, rfl, ⟨hu, h₀⟩, hc⟩
  | [], [], _, h | [], _ :: _, _, h => h.elim
  | _ :: _ :: _, [], _, ⟨_, h⟩ => by cases h

theorem matchesL_nil_inv {C : Ctx} {a' : List BValType} (h : C.MatchesL a' []) : a' = [] := by
  cases a' with
  | nil => rfl
  | cons _ _ => exact h.elim


section Complete

variable {C : Ctx} (hrefl : ∀ t, C.sub t t = true)
include hrefl

theorem matches_sub {u t : BValType} (h : C.Matches u t) : C.sub u t = true := by
  rcases h with rfl | h
  · exact hrefl _
  · exact h

theorem popT_complete {pre : List BValType} {u t : BValType} {ι : Init} (h : C.Matches u t) :
    C.popT t (stOf (pre ++ [u]) ι) = .ok (stOf pre ι) := by
  simp [Ctx.popT, pop_stOf_snoc, matches_sub hrefl h, bind, Except.bind, pure, Except.pure]

theorem popTs_complete : ∀ {ts a' pre : List BValType} {ι : Init}, C.MatchesL a' ts →
    C.popTs ts (stOf (pre ++ a') ι) = .ok (stOf pre ι)
  | [], [], _, _, _ => by simp [Ctx.popTs]; rfl
  | t :: ts, u :: a₀, pre, ι, ⟨hu, h₀⟩ => by
    rw [popTs_cons, show pre ++ u :: a₀ = (pre ++ [u]) ++ a₀ by simp,
      popTs_complete h₀]
    exact popT_complete hrefl hu
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => h.elim

theorem apply_complete {sig : Sig} {a' pre : List BValType} {ι : Init} (h : C.MatchesL a' sig.1) :
    C.apply sig (stOf (pre ++ a') ι) = .ok (stOf (pre ++ sig.2) ι) := by
  simp [Ctx.apply, popTs_complete hrefl h, bind, Except.bind, pure, Except.pure, push_stOf]

omit hrefl in
theorem matchesL_single_inv {a' : List BValType} {t : BValType} (h : C.MatchesL a' [t]) :
    ∃ u, a' = [u] ∧ C.Matches u t := by
  obtain ⟨a₀, c, rfl, h₀, hc⟩ := matchesL_snoc_inv (L := []) h
  rw [matchesL_nil_inv h₀]; exact ⟨c, rfl, hc⟩

theorem step_complete {i : BInstr} (hf : fragF0 i = true) {ι ι' : Init}
    {a a' b pre : List BValType} (hi : InstrT C ι i a b ι') (hm : C.MatchesL a' a) :
    checkInstr C (stOf (pre ++ a') ι) i = .ok (stOf (pre ++ b) ι') := by
  cases hi with
  | ext h =>
    rw [checkInstr_ext (inScope_iff.mpr (hasType_inScope h)), instrType?_eq_some_iff.mpr h]
    exact apply_complete hrefl hm
  | plain hs h => rw [checkInstr_plain hs, h]; exact apply_complete hrefl hm
  | nop => rw [matchesL_nil_inv hm]; simp [checkInstr, checkFlat]; rfl
  | drop t =>
    obtain ⟨u, rfl, -⟩ := matchesL_single_inv hm
    simp [checkInstr, checkFlat, pop_stOf_snoc, bind, Except.bind, pure, Except.pure]
  | localGet h hi =>
    rw [matchesL_nil_inv hm]
    simp only [checkInstr, checkFlat, h, List.append_nil]
    split
    · exact congrArg _ (push_stOf _ _ _)
    · rename_i hc
      rcases hi with hi | hi <;> simp_all [stOf]
  | localSet h =>
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hm
    simp only [checkInstr, checkFlat, h, bind, Except.bind, pure, Except.pure]
    rw [popT_complete hrefl hu]; simp [stOf]
  | localTee h =>
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hm
    simp only [checkInstr, checkFlat, h, bind, Except.bind, pure, Except.pure]
    rw [popT_complete hrefl hu]; simp [stOf, St.push, vals]
  | brIf hl =>
    obtain ⟨a₀, c, rfl, h₀, hc⟩ := matchesL_snoc_inv hm
    simp only [checkInstr, checkFlat, Ctx.label, hl, bind, Except.bind, pure, Except.pure]
    rw [← List.append_assoc, popT_complete hrefl hc]
    simp only [popTs_complete hrefl h₀, push_stOf]
  | _ => simp [fragF0, inScope, plainScope] at hf

/-- **Completeness** on `fragF0` for a reflexive `C.sub`. A declaratively typed sequence
from a reachable stack is accepted, and the checker ends in exactly the declarative
result. -/
theorem checkSeq_complete {is : List BInstr} (hf : ∀ i ∈ is, fragF0 i = true)
    {ι ι' : Init} {xs ys : List BValType} (h : SeqT C ι is xs ys ι') :
    checkSeq C (stOf xs ι) is = .ok (stOf ys ι') := by
  induction is generalizing xs ι with
  | nil => cases h; rw [checkSeq]; rfl
  | cons i is ih =>
    cases h with
    | cons hi hm hr =>
      rw [checkSeq_cons, step_complete hrefl (hf i (List.mem_cons_self ..)) hi hm]
      exact ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr

end Complete

theorem ebind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## `try_table` catch clauses -/

theorem exnTag_ok {C : Ctx} {t : Nat} {ps : List BValType} (h : C.exnTag t = .ok ps) :
    C.tagType? t = some (ps, []) := by
  simp only [Ctx.exnTag] at h
  split at h
  · cases h; assumption
  · simp [bad] at h
  · simp [bad] at h

theorem matchLabel_ok {C : Ctx} {ts : List BValType} {l : Nat} (h : C.matchLabel ts l = .ok ()) :
    ∃ L, C.labels[l]? = some L ∧ C.subs ts L = true := by
  unfold Ctx.matchLabel at h
  obtain ⟨L, hL, h⟩ := ebind_ok h
  have hlab : C.labels[l]? = some L := by
    simp only [Ctx.label] at hL; split at hL <;> simp_all [bad, pure, Except.pure]
  refine ⟨L, hlab, ?_⟩
  cases hs : C.subs ts L
  · simp [hs, bad] at h
  · rfl

theorem checkCatch_sound {C : Ctx} {c : Catch Spelling.binary} (h : C.checkCatch c = .ok ()) :
    CatchT C c := by
  cases c with
  | «catch» t l =>
    obtain ⟨ps, hp, h⟩ := ebind_ok h
    obtain ⟨L, hL, hm⟩ := matchLabel_ok h
    exact .catch (exnTag_ok hp) hL hm
  | catchRef t l =>
    obtain ⟨ps, hp, h⟩ := ebind_ok h
    obtain ⟨L, hL, hm⟩ := matchLabel_ok h
    exact .catchRef (exnTag_ok hp) hL hm
  | catchAll l =>
    obtain ⟨L, hL, hm⟩ := matchLabel_ok h
    exact .catchAll hL hm
  | catchAllRef l =>
    obtain ⟨L, hL, hm⟩ := matchLabel_ok h
    exact .catchAllRef hL hm

theorem forM_catches {C : Ctx} : ∀ {cs : List (Catch Spelling.binary)},
    cs.forM C.checkCatch = .ok () → ∀ c ∈ cs, CatchT C c
  | [], _, _, hc => by cases hc
  | c :: cs, h, c', hc => by
    obtain ⟨u, h₁, h⟩ := ebind_ok (show (C.checkCatch c >>= fun _ => cs.forM C.checkCatch) = .ok () from h)
    rcases List.mem_cons.mp hc with rfl | hc
    · exact checkCatch_sound (by cases u; exact h₁)
    · exact forM_catches h c' hc

theorem checkCatch_complete {C : Ctx} {c : Catch Spelling.binary} (h : CatchT C c) :
    C.checkCatch c = .ok () := by
  cases h with
  | «catch» ht hl hm | catchRef ht hl hm =>
    simp [Ctx.checkCatch, Ctx.exnTag, Ctx.matchLabel, Ctx.label, ht, hl, hm, bind, Except.bind,
      pure, Except.pure]
  | catchAll hl hm | catchAllRef hl hm =>
    simp [Ctx.checkCatch, Ctx.matchLabel, Ctx.label, hl, hm, bind, Except.bind, pure,
      Except.pure]

theorem forM_catches_complete {C : Ctx} : ∀ {cs : List (Catch Spelling.binary)},
    (∀ c ∈ cs, CatchT C c) → cs.forM C.checkCatch = .ok ()
  | [], _ => rfl
  | c :: cs, h => by
    show (C.checkCatch c >>= fun _ => cs.forM C.checkCatch) = .ok ()
    rw [checkCatch_complete (h c (by simp)), forM_catches_complete (fun c' hc => h c' (by simp [hc]))]
    rfl

/-! ## Structured control: soundness on `fragF2` -/

theorem blockSig_ok {C : Ctx} {bt : Option (BlockType Spelling.binary)} {sig : Sig}
    (h : C.blockSig bt = .ok sig) : C.blockSig? bt = some sig := by
  rcases bt with _ | ⟨x⟩ | ⟨t⟩
  · cases h; rfl
  · simp only [Ctx.blockSig, Ctx.blockSig?] at *
    split at h
    · cases h; assumption
    · cases h
  · simp only [Ctx.blockSig, Ctx.blockSig?] at *
    split at h
    · cases h; simp_all
    · cases h

theorem finish_sound {C : Ctx} {rs ys : List BValType} {ι : Init}
    (h : C.finish rs (stOf ys ι) = .ok ()) : C.MatchesL ys rs := by
  simp only [Ctx.finish, bind, Except.bind] at h
  cases h₁ : C.popTs rs (stOf ys ι) with
  | error e => simp [h₁] at h
  | ok s₁ =>
    simp only [h₁] at h
    obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
    cases pre with
    | nil => simpa using subs_matchesL hs
    | cons p pre => simp [stOf, vals, bad] at h

/-- The body of a block: the checker runs it from the block's parameters, checks its
results, then continues with `k`. -/
theorem block_body_sound {C : Ctx} {ps rs : List BValType} {ι : Init}
    {body : List BInstr} {k : BM St} {s : St}
    (seq : ∀ {s}, checkSeq C (stOf ps ι) body = .ok s →
      ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι body ps ys ι')
    (h : (do
      let inner ← checkSeq C (stOf ps ι) body
      Ctx.finish C rs inner
      k : BM St) = .ok s) :
    (∃ ι', SeqOk C ι body ps rs ι') ∧ k = .ok s := by
  simp only [bind, Except.bind] at h
  cases h₂ : checkSeq C (stOf ps ι) body with
  | error err => rw [h₂] at h; cases h
  | ok s₂ =>
    rw [h₂] at h
    obtain ⟨ys, ι'', rfl, ht⟩ := seq h₂
    dsimp only at h
    cases h₃ : C.finish rs (stOf ys ι'') with
    | error err => rw [h₃] at h; cases h
    | ok u =>
      rw [h₃] at h
      exact ⟨⟨ι'', ⟨ht, finish_sound h₃⟩⟩, h⟩

mutual

theorem step_sound2 (i : BInstr) (hf : fragF2 i = true) {C : Ctx} {xs : List BValType}
    {ι : Init} {s : St} (h : checkInstr C (stOf xs ι) i = .ok s) : StepT C ι i xs s := by
  cases i
  case block l bt body =>
    obtain rfl : l = () := rfl
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => simp [hb] at h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      simp only [hb] at h
      cases h₁ : C.popTs ps (stOf xs ι) with
      | error e => simp [h₁] at h
      | ok s₁ =>
        simp only [h₁] at h
        obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
        obtain ⟨⟨ι', hok⟩, hk⟩ := block_body_sound
          (fun h => seq_sound2 body (by simpa [fragF2] using hf) h) h
        cases hk
        exact ⟨pre, ps, a', rs, ι, .block (blockSig_ok hb) hok, subs_matchesL hs, rfl,
          push_stOf _ _ _⟩
  case loop l bt body =>
    obtain rfl : l = () := rfl
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => simp [hb] at h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      simp only [hb] at h
      cases h₁ : C.popTs ps (stOf xs ι) with
      | error e => simp [h₁] at h
      | ok s₁ =>
        simp only [h₁] at h
        obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
        obtain ⟨⟨ι', hok⟩, hk⟩ := block_body_sound
          (fun h => seq_sound2 body (by simpa [fragF2] using hf) h) h
        cases hk
        exact ⟨pre, ps, a', rs, ι, .loop (blockSig_ok hb) hok, subs_matchesL hs, rfl,
          push_stOf _ _ _⟩
  case tryTable l bt cs body =>
    obtain rfl : l = () := rfl
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => simp [hb] at h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      simp only [hb] at h
      cases hc : cs.forM C.checkCatch with
      | error e => rw [hc] at h; cases h
      | ok u =>
        rw [hc] at h; dsimp only at h
        cases h₁ : C.popTs ps (stOf xs ι) with
        | error e => simp [h₁] at h
        | ok s₁ =>
          simp only [h₁] at h
          obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
          obtain ⟨⟨ι', hok⟩, hk⟩ := block_body_sound
            (fun h => seq_sound2 body (by simpa [fragF2] using hf) h) h
          cases hk
          exact ⟨pre, ps, a', rs, ι,
            .tryTable (blockSig_ok hb) (forM_catches (by cases u; exact hc)) hok,
            subs_matchesL hs, rfl, push_stOf _ _ _⟩
  case «if» l bt t e =>
    obtain rfl : l = () := rfl
    simp only [fragF2, Bool.and_eq_true] at hf
    simp only [checkInstr, bind, Except.bind] at h
    cases hb : C.blockSig bt with
    | error e => simp [hb] at h
    | ok sig =>
      obtain ⟨ps, rs⟩ := sig
      simp only [hb] at h
      cases h₀ : C.popT .i32 (stOf xs ι) with
      | error e => simp [h₀] at h
      | ok s₀ =>
        simp only [h₀] at h
        obtain ⟨pre₀, c, rfl, hc, rfl⟩ := popT_sound h₀
        cases h₁ : C.popTs ps (stOf pre₀ ι) with
        | error e => simp [h₁] at h
        | ok s₁ =>
          simp only [h₁] at h
          obtain ⟨pre, a', rfl, hs, rfl⟩ := popTs_sound h₁
          obtain ⟨⟨ι₁, hok₁⟩, hk⟩ := block_body_sound
            (fun h => seq_sound2 t hf.1 h) h
          obtain ⟨⟨ι₂, hok₂⟩, hk⟩ := block_body_sound
            (fun h => seq_sound2 e hf.2 h) hk
          cases hk
          exact ⟨pre, ps ++ [.i32], a' ++ [c], rs, ι, by exact .if (blockSig_ok hb) hok₁ hok₂,
            matchesL_append (subs_matchesL hs) ⟨.inr hc, trivial⟩, by simp, push_stOf _ _ _⟩
  all_goals
    first
    | exact step_sound (by simpa [fragF2] using hf) h
    | (exfalso; simp_all [fragF2, fragF1, fragF0, inScope, plainScope])
termination_by sizeOf i

theorem seq_sound2 (is : List BInstr) (hf : fragF2L is = true) {C : Ctx}
    {xs : List BValType} {ι : Init} {s : St} (h : checkSeq C (stOf xs ι) is = .ok s) :
    ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι is xs ys ι' := by
  match is, hf, h with
  | [], _, h => rw [checkSeq] at h; cases h; exact ⟨xs, ι, rfl, .nil⟩
  | i :: is, hf, h =>
    simp only [fragF2L, Bool.and_eq_true] at hf
    rw [checkSeq_cons] at h
    cases h₁ : checkInstr C (stOf xs ι) i with
    | error e => simp [h₁, bind, Except.bind] at h
    | ok s₁ =>
      simp only [h₁, bind, Except.bind] at h
      obtain ⟨pre, a, a', b, ι₁, hi, hm, rfl, rfl⟩ := step_sound2 i hf.1 h₁
      obtain ⟨ys, ι', rfl, hr⟩ := seq_sound2 is hf.2 h
      exact ⟨ys, ι', rfl, .cons hi hm hr⟩
termination_by sizeOf is

end

/-! ## Principal results on `fragF1` -/

section Principal

variable {C : Ctx} (L : C.SubLaws)
include L

omit L in
theorem matchesL_append_inv : ∀ {xs₀ pre a : List BValType}, C.MatchesL xs₀ (pre ++ a) →
    ∃ pre₀ a₀, xs₀ = pre₀ ++ a₀ ∧ C.MatchesL pre₀ pre ∧ C.MatchesL a₀ a
  | xs₀, [], a, h => ⟨[], xs₀, rfl, by cases xs₀ <;> trivial, h⟩
  | u :: xs₀, _ :: pre, a, ⟨hu, h⟩ => by
    obtain ⟨pre₀, a₀, rfl, h₁, h₂⟩ := matchesL_append_inv h
    exact ⟨u :: pre₀, a₀, rfl, ⟨hu, h₁⟩, h₂⟩
  | [], _ :: _, _, h => h.elim

theorem matches_trans {u v t : BValType} (h₁ : C.Matches u v) (h₂ : C.Matches v t) :
    C.Matches u t := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (L.trans _ _ _ h₁ h₂)

theorem matchesL_trans : ∀ {as bs cs : List BValType}, C.MatchesL as bs → C.MatchesL bs cs →
    C.MatchesL as cs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ =>
    ⟨matches_trans L h₁ h₃, matchesL_trans h₂ h₄⟩
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _
  | _ :: _, _ :: _, [], _, h => h.elim

omit L in
theorem matchesL_length : ∀ {as bs : List BValType}, C.MatchesL as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [matchesL_length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- One step from a more precise stack: the checker accepts and its result is at least as
precise as the declarative one. -/
theorem step_principal {i : BInstr} (hf : fragF1 i = true) {ι ι' : Init}
    {a a₀ b pre₀ : List BValType} (hi : InstrT C ι i a b ι') (hm : C.MatchesL a₀ a) :
    ∃ b₀, checkInstr C (stOf (pre₀ ++ a₀) ι) i = .ok (stOf (pre₀ ++ b₀) ι') ∧
      C.MatchesL b₀ b := by
  cases hi with
  | ext h =>
    exact ⟨_, by rw [checkInstr_ext (inScope_iff.mpr (hasType_inScope h)),
      instrType?_eq_some_iff.mpr h]; exact apply_complete L.refl hm, matchesL_refl C _⟩
  | plain hs h =>
    exact ⟨_, by rw [checkInstr_plain hs, h]; exact apply_complete L.refl hm, matchesL_refl C _⟩
  | nop => exact ⟨[], step_complete L.refl (by simp [fragF0]) .nop hm, trivial⟩
  | drop t => exact ⟨[], step_complete L.refl (by simp [fragF0]) (.drop t) hm, trivial⟩
  | localGet h hi => exact ⟨_, step_complete L.refl (by simp [fragF0]) (.localGet h hi) hm, matchesL_refl C _⟩
  | localSet h => exact ⟨[], step_complete L.refl (by simp [fragF0]) (.localSet h) hm, trivial⟩
  | localTee h => exact ⟨_, step_complete L.refl (by simp [fragF0]) (.localTee h) hm, matchesL_refl C _⟩
  | brIf hl => exact ⟨_, step_complete L.refl (by simp [fragF0]) (.brIf hl) hm, matchesL_refl C _⟩
  | refIsNull r =>
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hm
    obtain ⟨r₀, rfl⟩ : ∃ r₀, u = .ref r₀ := by
      rcases hu with rfl | hu
      · exact ⟨r, rfl⟩
      · exact L.refKind _ _ hu
    refine ⟨[.i32], ?_, matchesL_refl C _⟩
    simp only [checkInstr, checkFlat, bind, Except.bind]
    rw [show (stOf (pre₀ ++ [.ref r₀]) ι).popRef = .ok (some r₀, stOf pre₀ ι) by
      simp [St.popRef, pop_stOf_snoc, bind, Except.bind, pure, Except.pure]]
    simp [pure, Except.pure, push_stOf]
  | refAsNonNull r =>
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hm
    obtain ⟨r₀, rfl⟩ : ∃ r₀, u = .ref r₀ := by
      rcases hu with rfl | hu
      · exact ⟨r, rfl⟩
      · exact L.refKind _ _ hu
    refine ⟨[.ref ⟨false, r₀.typ⟩], ?_, ⟨?_, trivial⟩⟩
    · simp only [checkInstr, checkFlat, bind, Except.bind]
      rw [show (stOf (pre₀ ++ [.ref r₀]) ι).popRef = .ok (some r₀, stOf pre₀ ι) by
        simp [St.popRef, pop_stOf_snoc, bind, Except.bind, pure, Except.pure]]
      simp [pure, Except.pure, push_stOf]
    · rcases hu with hu | hu
      · cases hu; exact .inl rfl
      · exact .inr (L.nonNull _ _ hu)
  | select t hn =>
    obtain ⟨a₁, c, rfl, h₁, hc⟩ := matchesL_snoc_inv (L := [t, t]) hm
    obtain ⟨a₂, v, rfl, h₂, hv⟩ := matchesL_snoc_inv (L := [t]) h₁
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv h₂
    have e : ∀ {w}, C.Matches w t → w = t := fun {w} h => by
      rcases h with rfl | h
      · rfl
      · exact L.numInv _ _ hn h
    have ec : c = .i32 := by
      rcases hc with rfl | hc
      · rfl
      · exact L.numInv _ _ rfl hc
    rw [e hu, e hv, ec]
    refine ⟨[t], ?_, matchesL_refl C _⟩
    have h₃ : C.popT .i32 (stOf (pre₀ ++ [t] ++ [t] ++ [.i32]) ι) = .ok (stOf (pre₀ ++ [t] ++ [t]) ι) :=
      popT_complete L.refl (.inl rfl)
    simp only [checkInstr, checkFlat, bind, Except.bind]
    rw [show pre₀ ++ ([t] ++ [t] ++ [.i32]) = pre₀ ++ [t] ++ [t] ++ [.i32] by simp, h₃]
    simp only [pop_stOf_snoc, hn, beq_self_eq_true, Bool.and_self, ite_true, pure, Except.pure]
    rw [push_stOf]
  | selectT t hv =>
    obtain ⟨a₁, c, rfl, h₁, hc⟩ := matchesL_snoc_inv (L := [t, t]) hm
    obtain ⟨a₂, v, rfl, h₂, hv'⟩ := matchesL_snoc_inv (L := [t]) h₁
    obtain ⟨u, rfl, hu⟩ := matchesL_single_inv h₂
    refine ⟨[t], ?_, matchesL_refl C _⟩
    have h₃ : C.popT .i32 (stOf (pre₀ ++ [u] ++ [v] ++ [c]) ι) = .ok (stOf (pre₀ ++ [u] ++ [v]) ι) :=
      popT_complete L.refl hc
    have h₄ : C.popT t (stOf (pre₀ ++ [u] ++ [v]) ι) = .ok (stOf (pre₀ ++ [u]) ι) :=
      popT_complete L.refl hv'
    have h₅ : C.popT t (stOf (pre₀ ++ [u]) ι) = .ok (stOf pre₀ ι) := popT_complete L.refl hu
    simp only [checkInstr, checkFlat, bind, Except.bind, hv]
    rw [show pre₀ ++ ([u] ++ [v] ++ [c]) = pre₀ ++ [u] ++ [v] ++ [c] by simp, h₃]
    dsimp only
    rw [h₄]; dsimp only; rw [h₅]; dsimp only
    simp only [pure, Except.pure, push_stOf, ite_true]
  | _ => simp [fragF1, fragF0, inScope, plainScope] at hf

/-- **Principal-result completeness** on `fragF1`. If `is` has type `xs → ys` and the
checker starts from a stack `xs₀` that matches `xs`, it accepts and ends in a stack `ys₀`
that matches `ys`. -/
theorem checkSeq_principal {is : List BInstr} (hf : ∀ i ∈ is, fragF1 i = true)
    {ι ι' : Init} {xs ys xs₀ : List BValType} (h : SeqT C ι is xs ys ι')
    (h₀ : C.MatchesL xs₀ xs) :
    ∃ ys₀, checkSeq C (stOf xs₀ ι) is = .ok (stOf ys₀ ι') ∧ C.MatchesL ys₀ ys := by
  induction is generalizing xs xs₀ ι with
  | nil => cases h; exact ⟨xs₀, by rw [checkSeq]; rfl, h₀⟩
  | cons i is ih =>
    cases h with
    | cons hi hm hr =>
      obtain ⟨pre₀, a₀, rfl, hp, ha⟩ := matchesL_append_inv h₀
      obtain ⟨b₀, hs, hb⟩ :=
        step_principal L (hf i (List.mem_cons_self ..)) hi (matchesL_trans L ha hm)
      rw [checkSeq_cons, hs]
      exact ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hr (matchesL_append hp hb)

theorem finish_complete {rs ys : List BValType} {ι : Init} (h : C.MatchesL ys rs) :
    C.finish rs (stOf ys ι) = .ok () := by
  have := popTs_complete L.refl (pre := []) (ι := ι) h
  simp only [List.nil_append] at this
  unfold Ctx.finish; simp only [bind, Except.bind]; rw [this]
  simp [stOf, vals, pure, Except.pure]

omit L in
theorem blockSig_of {bt : Option (BlockType Spelling.binary)} {sig : Sig}
    (h : C.blockSig? bt = some sig) : C.blockSig bt = .ok sig := by
  rcases bt with _ | ⟨x⟩ | ⟨t⟩
  · cases h; rfl
  · simp only [Ctx.blockSig, Ctx.blockSig?] at *; rw [h]; rfl
  · simp only [Ctx.blockSig, Ctx.blockSig?] at *
    split at h
    · cases h; simp_all; rfl
    · cases h

end Principal

theorem subLaws_withLabel {C : Ctx} (L : C.SubLaws) (ls : List BValType) :
    (C.withLabel ls).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩

theorem matchesL_withLabel {C : Ctx} {l : List BValType} :
    ∀ {xs ys : List BValType}, (C.withLabel l).MatchesL xs ys → C.MatchesL xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => ⟨h₁, matchesL_withLabel h₂⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem stOf_init (ps pre : List BValType) (ι : Init) :
    ({ stk := List.map Opd.val ps.reverse, init := (stOf pre ι).init } : St) = stOf ps ι := rfl

/-- A block body run from its parameters: accepted, with results matching the block's. -/
theorem body_principal {C : Ctx} (L : C.SubLaws) (lbl : List BValType) {ps rs : List BValType}
    {ι ι' : Init} {body : List BInstr}
    (seq : ∀ {ys}, SeqT (C.withLabel lbl) ι body ps ys ι' →
      ∃ ys₀, checkSeq (C.withLabel lbl) (stOf ps ι) body = .ok (stOf ys₀ ι') ∧
        (C.withLabel lbl).MatchesL ys₀ ys)
    (h : SeqOk (C.withLabel lbl) ι body ps rs ι') :
    ∃ ys₀, checkSeq (C.withLabel lbl) (stOf ps ι) body = .ok (stOf ys₀ ι') ∧
      C.finish rs (stOf ys₀ ι') = .ok () := by
  obtain ⟨ht, hm⟩ := h
  obtain ⟨ys₀, hc, hy⟩ := seq ht
  exact ⟨ys₀, hc, finish_complete L (matchesL_withLabel (matchesL_trans (subLaws_withLabel L lbl) hy hm))⟩

mutual

theorem step_principal2 {C : Ctx} (L : C.SubLaws) {i : BInstr} (hf : fragF2 i = true)
    {ι ι' : Init} {a a₀ b pre₀ : List BValType} (hi : InstrT C ι i a b ι')
    (hm : C.MatchesL a₀ a) :
    ∃ b₀, checkInstr C (stOf (pre₀ ++ a₀) ι) i = .ok (stOf (pre₀ ++ b₀) ι') ∧
      C.MatchesL b₀ b := by
  by_cases h1 : fragF1 i = true
  · exact step_principal L h1 hi hm
  cases hi
  case block hb hok =>
    obtain ⟨ys₀, hc, hfin⟩ := body_principal L _
      (fun ht => seq_principal2 (subLaws_withLabel L _) (by simpa [fragF2] using hf) ht
        (matchesL_refl _ _)) hok
    refine ⟨_, ?_, matchesL_refl C _⟩
    simp only [checkInstr, bind, Except.bind, blockSig_of hb, popTs_complete L.refl hm]
    simp only [stOf_init, hc, hfin, pure, Except.pure, push_stOf]
  case loop hb hok =>
    obtain ⟨ys₀, hc, hfin⟩ := body_principal L _
      (fun ht => seq_principal2 (subLaws_withLabel L _) (by simpa [fragF2] using hf) ht
        (matchesL_refl _ _)) hok
    refine ⟨_, ?_, matchesL_refl C _⟩
    simp only [checkInstr, bind, Except.bind, blockSig_of hb, popTs_complete L.refl hm]
    simp only [stOf_init, hc, hfin, pure, Except.pure, push_stOf]
  case tryTable hc hb hok =>
    obtain ⟨ys₀, hcs, hfin⟩ := body_principal L _
      (fun ht => seq_principal2 (subLaws_withLabel L _) (by simpa [fragF2] using hf) ht
        (matchesL_refl _ _)) hok
    refine ⟨_, ?_, matchesL_refl C _⟩
    simp only [checkInstr, bind, Except.bind, blockSig_of hb, forM_catches_complete hc,
      popTs_complete L.refl hm]
    simp only [stOf_init, hcs, hfin, pure, Except.pure, push_stOf]
  case «if» hb hok₁ hok₂ =>
    simp only [fragF2, Bool.and_eq_true] at hf
    obtain ⟨a₁, c, rfl, h₁, hc⟩ := matchesL_snoc_inv hm
    obtain ⟨ys₁, hc₁, hfin₁⟩ := body_principal L _
      (fun ht => seq_principal2 (subLaws_withLabel L _) hf.1 ht (matchesL_refl _ _)) hok₁
    obtain ⟨ys₂, hc₂, hfin₂⟩ := body_principal L _
      (fun ht => seq_principal2 (subLaws_withLabel L _) hf.2 ht (matchesL_refl _ _)) hok₂
    refine ⟨_, ?_, matchesL_refl C _⟩
    simp only [checkInstr, bind, Except.bind, blockSig_of hb]
    rw [← List.append_assoc, popT_complete L.refl hc]
    simp only [popTs_complete L.refl h₁, stOf_init, hc₁, hfin₁, hc₂, hfin₂, pure, Except.pure,
      push_stOf]
  case ext h => exact absurd (by simp [fragF1, fragF0, inScope_iff.mpr (hasType_inScope h)]) h1
  case plain hs _ => exact absurd (by simp [fragF1, fragF0, hs]) h1
  all_goals simp_all [fragF2, fragF1, fragF0, inScope, plainScope]
termination_by sizeOf i

theorem seq_principal2 {C : Ctx} (L : C.SubLaws) {is : List BInstr} (hf : fragF2L is = true)
    {ι ι' : Init} {xs ys xs₀ : List BValType} (h : SeqT C ι is xs ys ι')
    (h₀ : C.MatchesL xs₀ xs) :
    ∃ ys₀, checkSeq C (stOf xs₀ ι) is = .ok (stOf ys₀ ι') ∧ C.MatchesL ys₀ ys := by
  match is, hf, h with
  | [], _, h => cases h; exact ⟨xs₀, by rw [checkSeq]; rfl, h₀⟩
  | i :: is, hf, h =>
    simp only [fragF2L, Bool.and_eq_true] at hf
    cases h with
    | cons hi hm hr =>
      obtain ⟨pre₀, a₀, rfl, hp, ha⟩ := matchesL_append_inv h₀
      obtain ⟨b₀, hs, hb⟩ := step_principal2 L hf.1 hi (matchesL_trans L ha hm)
      rw [checkSeq_cons, hs]
      exact seq_principal2 L hf.2 hr (matchesL_append hp hb)
termination_by sizeOf is

end

/-! ## The conditions are needed -/

theorem irrefl_seqT : SeqT irreflCtx #[false] irreflSeq [] [] #[true] := by
  have h₂ : SeqT irreflCtx #[false] [.localSet 0] ([] ++ [.i32]) [] #[true] :=
    .cons (pre := []) (a' := [.i32]) (.localSet rfl) ⟨.inl rfl, trivial⟩ (.nil (t := []))
  exact .cons (pre := []) (a' := []) (.plain rfl rfl) trivial h₂

theorem irrefl_rejected (s : St) : checkSeq irreflCtx (stOf [] #[false]) irreflSeq ≠ .ok s := by
  have : checkSeq irreflCtx (stOf [] #[false]) irreflSeq = .error "type mismatch" := rfl
  rw [this]; exact fun h => by cases h

theorem eqAnyCtx_refl (t : BValType) : eqAnyCtx.sub t t = true := by simp [eqAnyCtx]

theorem eqAny_seqT :
    SeqT eqAnyCtx #[] [.refAsNonNull] [.ref ⟨true, .eq⟩] [.ref ⟨false, .any⟩] #[] :=
  .cons (pre := []) (a' := [.ref ⟨true, .eq⟩]) (.refAsNonNull ⟨true, .any⟩)
    ⟨.inr rfl, trivial⟩ .nil

theorem eqAny_principal :
    checkSeq eqAnyCtx (stOf [.ref ⟨true, .eq⟩] #[]) [.refAsNonNull] =
      .ok (stOf [.ref ⟨false, .eq⟩] #[]) := rfl

/-! ## Exact statements -/

theorem checkSeq_ok_iff {C : Ctx} (L : C.SubLaws) {is : List BInstr}
    (hf : fragF2L is = true) {ι : Init} {xs : List BValType} :
    (∃ s, checkSeq C (stOf xs ι) is = .ok s) ↔ ∃ ys ι', SeqT C ι is xs ys ι' := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨ys, ι', -, ht⟩ := seq_sound2 is hf h
    exact ⟨ys, ι', ht⟩
  · rintro ⟨ys, ι', ht⟩
    obtain ⟨ys₀, h, -⟩ := seq_principal2 L hf ht (matchesL_refl C xs)
    exact ⟨_, h⟩

theorem checkSeq_iff {C : Ctx} (hrefl : ∀ t, C.sub t t = true) {is : List BInstr}
    (hf : ∀ i ∈ is, fragF0 i = true) {ι ι' : Init} {xs ys : List BValType} :
    checkSeq C (stOf xs ι) is = .ok (stOf ys ι') ↔ SeqT C ι is xs ys ι' := by
  refine ⟨fun h => ?_, checkSeq_complete hrefl hf⟩
  obtain ⟨ys', ι'', he, ht⟩ :=
    checkSeq_sound (fun i hi => by simp [fragF1, hf i hi]) h
  obtain ⟨rfl, rfl⟩ := stOf_inj he; exact ht

theorem exact_fails_F1 :
    (∀ t, eqAnyCtx.sub t t = true) ∧
    SeqT eqAnyCtx #[] [.refAsNonNull] [.ref ⟨true, .eq⟩] [.ref ⟨false, .any⟩] #[] ∧
    checkSeq eqAnyCtx (stOf [.ref ⟨true, .eq⟩] #[]) [.refAsNonNull] ≠
      .ok (stOf [.ref ⟨false, .any⟩] #[]) := by
  refine ⟨eqAnyCtx_refl, eqAny_seqT, ?_⟩
  rw [eqAny_principal]
  intro h; cases h

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
