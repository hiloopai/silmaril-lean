module

public import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Silmaril.Semantics.SparcTso.Footprint.Thms
public import Silmaril.X86.MemoryModel.SparcTsoFifo.Thms

/-!
# FIFO machine actions as footprint steps: proofs
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint

open Silmaril.Semantics.SparcTso BState
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (Execution)

universe u

variable {Loc Val : Type u} [DecidableEq Loc]

/-! ## Counting and the newest buffered write -/

theorem bufCount_cons (y : Loc) (w : Val) (L : Buf Loc Val) (x : Loc) :
    bufCount ((y, w) :: L) x = (if y = x then 1 else 0) + bufCount L x := by
  by_cases h : y = x <;> simp [bufCount, h, Nat.add_comm]

theorem lookup_cons (y : Loc) (w : Val) (L : Buf Loc Val) (x : Loc) :
    Buf.lookup ((y, w) :: L) x = (Buf.lookup L x).or (if y = x then some w else none) := by
  rw [show (y, w) :: L = [(y, w)] ++ L from rfl, Buf.lookup_append]
  simp [Buf.lookup]

theorem lookup_eq_none_iff (L : Buf Loc Val) (x : Loc) :
    Buf.lookup L x = none ↔ bufCount L x = 0 := by
  induction L with
  | nil => simp [Buf.lookup, bufCount]
  | cons p L ih =>
      obtain ⟨y, w⟩ := p
      rw [lookup_cons, bufCount_cons]
      by_cases h : y = x <;> simp [h, ih]

theorem bufEntry_eq_zero_iff (L : Buf Loc Val) (x : Loc) :
    bufEntry L x = .zero ↔ bufCount L x = 0 := by
  unfold bufEntry
  cases hl : Buf.lookup L x with
  | none => simpa using (lookup_eq_none_iff L x).mp hl
  | some v =>
      have hc : bufCount L x ≠ 0 := fun h => by
        rw [← lookup_eq_none_iff] at h; simp [hl] at h
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
      simp [hn, BEntry.mk]

theorem bufEntry_eq_succ_iff (L : Buf Loc Val) (x : Loc) (v : Val) (n : ℕ) :
    bufEntry L x = .succ v n ↔ Buf.lookup L x = some v ∧ bufCount L x = n + 1 := by
  unfold bufEntry
  cases hl : Buf.lookup L x with
  | none => simp
  | some w =>
      have hc : bufCount L x ≠ 0 := fun h => by
        rw [← lookup_eq_none_iff] at h; simp [hl] at h
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
      simp [hk, BEntry.mk, eq_comm]

/-- `bufEntry` of a buffer with `(x, v)` appended. -/
theorem bufEntry_snoc (L : Buf Loc Val) (x : Loc) (v : Val) (y : Loc) :
    bufEntry (L ++ [(x, v)]) y =
      if x = y then .succ v (bufCount L y) else bufEntry L y := by
  have hc : bufCount (L ++ [(x, v)]) y = bufCount L y + (if x = y then 1 else 0) := by
    by_cases h : x = y <;> simp [bufCount, List.filter_append, h]
  by_cases h : x = y
  · subst h
    simp only [ite_true, bufEntry_eq_succ_iff]
    exact ⟨by rw [Buf.lookup_snoc]; simp, by simpa using hc⟩
  · simp only [h, ite_false]
    unfold bufEntry
    simp [Buf.lookup_snoc, h, hc]

/-- Dropping the oldest entry `(x, v)` of a buffer with `x̄ : w_{n+1}` leaves `w_n`. -/
theorem bufEntry_tail (x : Loc) (v : Val) (rest : Buf Loc Val) (y : Loc) :
    bufEntry rest y = if x = y then
      (match bufEntry ((x, v) :: rest) y with
        | .succ w n => BEntry.mk w n
        | .zero => .zero)
      else bufEntry ((x, v) :: rest) y := by
  by_cases h : x = y
  · subst h
    simp only [ite_true]
    have hcnt := bufCount_cons x v rest x
    simp only [ite_true] at hcnt
    have hsucc : bufEntry ((x, v) :: rest) x =
        .succ ((Buf.lookup rest x).getD v) (bufCount rest x) := by
      rw [bufEntry_eq_succ_iff, lookup_cons, hcnt]
      refine ⟨?_, by omega⟩
      cases Buf.lookup rest x <;> simp
    rw [hsucc]
    simp only
    unfold bufEntry
    cases hl : Buf.lookup rest x with
    | none => simp [(lookup_eq_none_iff rest x).mp hl, BEntry.mk]
    | some w => simp
  · simp only [h, ite_false]
    unfold bufEntry
    simp [lookup_cons, bufCount_cons, h]

theorem bufEntry_count (L : Buf Loc Val) (x : Loc) : (bufEntry L x).count = bufCount L x := by
  unfold bufEntry
  cases hl : Buf.lookup L x with
  | none => simp [BEntry.count, (lookup_eq_none_iff L x).mp hl]
  | some v => exact BEntry.count_mk v _

/-! ## Encoded states -/

omit [DecidableEq Loc] in
theorem upd_empty (σ : BState Loc Val) : upd σ empty = σ := by
  funext l; simp [BState.upd, BState.union, BState.sdiff, BState.empty]

theorem encode_snoc (m : Loc → Val) (L : Buf Loc Val) (x : Loc) (v : Val) :
    encode m (L ++ [(x, v)]) = upd (encode m L) (bf x (.succ v (bufCount L x))) := by
  funext l
  cases l with
  | glob y => simp [encode, BState.upd, BState.union, BState.sdiff, BState.bf]
  | buf y =>
      by_cases h : y = x
      · subst h; simp [encode, BState.upd, BState.union, BState.sdiff, BState.bf, bufEntry_snoc]
      · simp [encode, BState.upd, BState.union, BState.sdiff, BState.bf, bufEntry_snoc, h, Ne.symm h]

theorem encode_flush (m : Loc → Val) (x : Loc) (v w : Val) (rest : Buf Loc Val) (n : ℕ)
    (hw : bufEntry ((x, v) :: rest) x = .succ w n) :
    encode (Function.update m x v) rest =
      upd (encode m ((x, v) :: rest)) (union (gl x v) (bf x (BEntry.mk w n))) := by
  funext l
  cases l with
  | glob y =>
      by_cases h : y = x
      · subst h; simp [encode, BState.upd, BState.union, BState.sdiff, BState.gl, BState.bf]
      · simp [encode, BState.upd, BState.union, BState.sdiff, BState.gl, BState.bf, h]
  | buf y =>
      have ht := bufEntry_tail x v rest y
      by_cases h : y = x
      · subst h; simp [encode, BState.upd, BState.union, BState.sdiff, BState.gl, BState.bf, ht, hw]
      · simp [encode, BState.upd, BState.union, BState.sdiff, BState.gl, BState.bf, h, Ne.symm h, ht]

theorem bufEntry_cons_self (x : Loc) (v : Val) (rest : Buf Loc Val) :
    ∃ w n, bufEntry ((x, v) :: rest) x = .succ w n := by
  cases h : bufEntry ((x, v) :: rest) x with
  | zero =>
      have := (bufEntry_eq_zero_iff _ x).mp h
      simp [bufCount_cons] at this
  | succ w n => exact ⟨w, n, rfl⟩

/-! ## Machine actions are footprint steps -/

/-- Every action of one thread on the FIFO machine is a footprint step of the encoded
states. -/
theorem fpStep_of_threadStep {σ σ' : (Loc → Val) × Buf Loc Val} {a : Act Loc Val}
    (h : ThreadStep σ a σ') : FpStep (encode σ.1 σ.2) a (encode σ'.1 σ'.2) := by
  cases h with
  | write m x v rest =>
      obtain ⟨w, n, hw⟩ := bufEntry_cons_self x v rest
      refine ⟨(union (gl x (m x)) (bf x (BEntry.mk w (n + 1))),
        union (gl x v) (bf x (BEntry.mk w n))), ⟨m x, w, n, rfl⟩, ?_, encode_flush m x v w rest n hw⟩
      intro l c hl
      cases l with
      | glob y =>
          by_cases h : y = x
          · subst h; simp [BState.union, BState.gl, BState.bf] at hl; simp [encode, hl]
          · simp [BState.union, BState.gl, BState.bf, h] at hl
      | buf y =>
          by_cases h : y = x
          · subst h; simp [BState.union, BState.gl, BState.bf] at hl; simp [encode, ← hl, hw, BEntry.mk]
          · simp [BState.union, BState.gl, BState.bf, h] at hl
  | read m L x =>
      cases hl : Buf.lookup L x with
      | none =>
          have hz : bufEntry L x = .zero := by unfold bufEntry; rw [hl]
          refine ⟨(union (gl x (m x)) (bf x (BEntry.mk (m x) 0)), empty), ?_, ?_, ?_⟩
          · simp only [Option.getD_none]; exact Or.inl rfl
          · intro l c hc
            cases l with
            | glob y =>
                by_cases h : y = x
                · subst h; simp [BState.union, BState.gl] at hc; simp [encode, hc]
                · simp [BState.union, BState.gl, BState.bf, h] at hc
            | buf y =>
                by_cases h : y = x
                · subst h; simp [BState.union, BState.gl, BState.bf, BEntry.mk] at hc; simp [encode, ← hc, hz]
                · simp [BState.union, BState.gl, BState.bf, h] at hc
          · exact (upd_empty _).symm
      | some w =>
          obtain ⟨n, hn⟩ : ∃ n, bufEntry L x = .succ w n := by
            have hc : bufCount L x ≠ 0 := fun h => by
              rw [← lookup_eq_none_iff] at h; simp [hl] at h
            obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
            exact ⟨n, (bufEntry_eq_succ_iff L x w n).mpr ⟨hl, hn⟩⟩
          refine ⟨(bf x (BEntry.mk w (n + 1)), empty), ?_, ?_, (upd_empty _).symm⟩
          · simp only [Option.getD_some]; exact Or.inr ⟨n, rfl⟩
          · intro l c hc
            cases l with
            | glob y => simp [BState.bf] at hc
            | buf y =>
                by_cases h : y = x
                · subst h; simp [BState.bf, BEntry.mk] at hc; simp [encode, ← hc, hn]
                · simp [BState.bf, h] at hc
  | skip m L => exact ⟨(empty, empty), rfl, fun _ _ h => by simp [BState.empty] at h, (upd_empty _).symm⟩
  | bufWrite m L x v =>
      refine ⟨(bf x (bufEntry L x), bf x (BEntry.mk v (bufCount L x + 1))), ?_, ?_, ?_⟩
      · cases h : bufEntry L x with
        | zero => exact ⟨v, 0, by simp [BEntry.mk, (bufEntry_eq_zero_iff L x).mp h]⟩
        | succ w k =>
            exact ⟨w, k + 1, by simp [BEntry.mk, ((bufEntry_eq_succ_iff L x w k).mp h).2]⟩
      · intro l c hc
        cases l with
        | glob y => simp [BState.bf] at hc
        | buf y =>
            by_cases h : y = x
            · subst h; simp [BState.bf] at hc; simp [encode, hc]
            · simp [BState.bf, h] at hc
      · exact encode_snoc m L x v

/-- A run of one thread is a run of footprint steps. -/
theorem fpRun_of_threadRun {σ σ' : (Loc → Val) × Buf Loc Val} {Λ : List (Act Loc Val)}
    (h : Execution ThreadStep σ Λ σ') : Execution FpStep (encode σ.1 σ.2) Λ (encode σ'.1 σ'.2) :=
  Silmaril.Memory.Execution.map (fun σ => encode σ.1 σ.2) (fun hs => fpStep_of_threadStep hs) h

/-- A thread's run on the machine is a run of footprint steps of that thread's encoded
states. -/
theorem fpRun_of_tagged {Tid : Type u} [DecidableEq Tid]
    {s s' : Silmaril.X86.MemoryModel.Tso.State Tid Loc Val} {t : Tid} {Λ : List (Act Loc Val)}
    (h : Execution TStep s (tag t Λ) s') :
    Execution FpStep (encode s.memory (s.buffer t)) Λ (encode s'.memory (s'.buffer t)) := by
  induction Λ generalizing s with
  | nil => cases h; exact .nil _
  | cons a Λ ih =>
      change Execution TStep s ((t, a) :: tag t Λ) s' at h
      cases h with
      | cons hp hr => exact .cons (fpStep_of_threadStep hp.1) (ih hr)

/-- From the denotation to footprints: a linearisation of a `P_T` pomset of a command
without `∥`, whose unbuffered reads see memory, is a run of footprint steps from the
encoded start state to the encoded final state of `exec_of_pt`. -/
theorem fpRun_of_pt {Tid : Type u} [DecidableEq Tid] {c : Cmd Loc Val} (hc : SingleThread c)
    {L L' : Buf Loc Val} {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L)
    {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ)
    {s : Silmaril.X86.MemoryModel.Tso.State Tid Loc Val} {t : Tid} (hs : s.buffer t = L)
    (hr : ReadsShared s (tag t Λ)) :
    Execution FpStep (encode s.memory L) Λ (encode (applyWrites s.memory Λ) L') := by
  have h := fpRun_of_tagged (exec_of_pt hc hP hΛ hs hr)
  simpa [hs] using h

/-! ## The converse, except for global writes -/

/-- A footprint step of a read, a buffer write or `δ` from an encoded state is a machine
action. -/
theorem threadStep_of_fpStep {m : Loc → Val} {L : Buf Loc Val} {a : Act Loc Val}
    {σ' : BState Loc Val} (ha : ∀ x v, a ≠ .write x v) (h : FpStep (encode m L) a σ') :
    ∃ m' L', ThreadStep (m, L) a (m', L') ∧ σ' = encode m' L' := by
  obtain ⟨s, hs, hsub, rfl⟩ := h
  cases a with
  | write x v => exact absurd rfl (ha x v)
  | skip =>
      rw [show s = (empty, empty) from hs]
      exact ⟨m, L, .skip m L, upd_empty _⟩
  | read x v =>
      rcases hs with rfl | ⟨n, rfl⟩
      · have hg := hsub (.glob x) v (by simp [BState.union, BState.gl])
        have hb := hsub (.buf x) .zero (by simp [BState.union, BState.gl, BState.bf, BEntry.mk])
        simp only [encode, Option.some.injEq] at hg hb
        have hl : Buf.lookup L x = none := by
          rw [lookup_eq_none_iff]; exact (bufEntry_eq_zero_iff L x).mp hb
        have := ThreadStep.read m L x
        rw [hl, Option.getD_none, hg] at this
        exact ⟨m, L, this, upd_empty _⟩
      · have hb := hsub (.buf x) (.succ v n) (by simp [BState.bf, BEntry.mk])
        simp only [encode, Option.some.injEq] at hb
        have hl := ((bufEntry_eq_succ_iff L x v n).mp hb).1
        have := ThreadStep.read m L x
        rw [hl, Option.getD_some] at this
        exact ⟨m, L, this, upd_empty _⟩
  | bufWrite x v =>
      obtain ⟨v', n, rfl⟩ := hs
      have hb := hsub (.buf x) (BEntry.mk v' n) (by simp [BState.bf])
      simp only [encode, Option.some.injEq] at hb
      have hn : n = bufCount L x := by
        have := congrArg BEntry.count hb
        rwa [bufEntry_count, BEntry.count_mk, eq_comm] at this
      subst hn
      refine ⟨m, L ++ [(x, v)], .bufWrite m L x v, ?_⟩
      rw [encode_snoc]
      rfl

/-- Global writes have no converse: with `y := 1` buffered before `x := 2`, the footprint
of `x := 2` applies to the encoded state, but the machine can only flush `y := 1`. -/
theorem write_fpStep_not_threadStep :
    FpStep (encode (fun _ => 0) ([(true, 1), (false, 2)] : Buf Bool ℕ)) (.write false 2)
        (upd (encode (fun _ => 0) [(true, 1), (false, 2)])
          (union (gl false 2) (bf false (BEntry.mk 2 0)))) ∧
      ¬ ∃ m' L', ThreadStep ((fun _ => 0), ([(true, 1), (false, 2)] : Buf Bool ℕ))
        (.write false 2) (m', L') := by
  refine ⟨⟨_, ⟨0, 2, 0, rfl⟩, fun l c hc => ?_, rfl⟩, ?_⟩
  · cases l with
    | glob y =>
        cases y <;> simp [BState.union, BState.gl, BState.bf] at hc
        · simp [encode, hc]
    | buf y =>
        cases y <;> simp [BState.union, BState.gl, BState.bf] at hc
        · simp [encode, ← hc, bufEntry, bufCount, Buf.lookup, BEntry.mk]
  · rintro ⟨m', L', h⟩
    cases h

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint
