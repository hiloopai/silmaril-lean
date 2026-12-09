module

public import Silmaril.Machine.BNIL.Agreement.Defs
import Silmaril.Proofs.Machine.BNIL.Agreement.Calls
public import Silmaril.Machine.BNIL.Agreement.GetDefs
import Silmaril.Proofs.Machine.BNIL.Agreement.Get
import Silmaril.Proofs.Machine.BNIL.Agreement.Length
import Silmaril.Proofs.Machine.BNIL.Agreement.Put
import Silmaril.Proofs.Machine.BNIL.Source

public section

namespace Silmaril.Machine.BNIL.Agreement.Proofs

open Silmaril.Proofs.Machine.BNIL.Simulation

private abbrev Complete {α : Type} (r : Except String α) :=
  r ≠ .error "instruction budget exhausted"

-- More fuel preserves every completed result, including semantic errors.
-- There is no premise about how much fuel the other two programs need.
private theorem source_more (p : Program) (l : MemoryLayout) (tag : UInt64)
    (f : Frame) (stack : Stack) (s : State) (fuel extra : Nat)
    (h : Complete (sourceRun p l tag fuel f stack s)) :
    sourceRun p l tag (extra + fuel) f stack s = sourceRun p l tag fuel f stack s := by
  induction fuel generalizing f stack s with
  | zero => exact (h rfl).elim
  | succ fuel ih =>
    rw [sourceRun] at h
    rw [Nat.add_succ, sourceRun, sourceRun]
    cases step : sourceStep p l tag f stack s with
    | error => rfl
    | ok r =>
      rw [step] at h
      cases r with
      | done => rfl
      | next => exact ih _ _ _ h

private theorem run_more (p : Program) (l : MemoryLayout) (call : Invocation)
    (s : State) (fuel extra : Nat) (h : Complete (run p l call.tag call.target call.args s fuel)) :
    run p l call.tag call.target call.args s (extra + fuel) =
      run p l call.tag call.target call.args s fuel := by
  by_cases valid : l.valid = true
  · simp only [run_eq _ _ _ _ _ _ _ valid] at h ⊢
    cases ent : entry p call.target call.args with
    | error => rfl
    | ok f =>
      rw [ent] at h
      exact source_more p l call.tag f [] s fuel extra h
  · simp only [run, valid]
    rfl

private theorem list_more (p : Program) (l : MemoryLayout) (cs : List Invocation)
    (s : State) (fuel extra : Nat) (h : Complete (runInvocations p l cs s fuel)) :
    runInvocations p l cs s (extra + fuel) = runInvocations p l cs s fuel := by
  by_cases valid : l.valid = true
  · induction cs generalizing s with
    | nil => simp only [runInvocations_nil _ _ _ _ valid]
    | cons call cs ih =>
      simp only [runInvocations_cons _ _ _ _ _ _ valid] at h ⊢
      have first : Complete (run p l call.tag call.target call.args s fuel) := by
        intro bad
        rw [bad] at h
        exact h rfl
      rw [run_more p l call s fuel extra first]
      cases eq : run p l call.tag call.target call.args s fuel with
      | error => rfl
      | ok out =>
        obtain ⟨w, next⟩ := out
        rw [eq] at h
        simp only [bind, Except.bind] at h ⊢
        have rest : Complete (runInvocations p l cs next fuel) := by
          intro bad
          rw [bad] at h
          exact h rfl
        rw [ih next rest]
  · simp only [runInvocations, valid]
    rfl

private theorem finite_iff {α : Type} (r : Nat → Except String α)
    (more : ∀ n k, Complete (r n) → r (k + n) = r n)
    (n : Nat) (hn : Complete (r n)) (out : Except String α) :
    (∃ m, r m = out ∧ Complete out) ↔ out = r n := by
  constructor
  · rintro ⟨m, rfl, hm⟩
    rw [← more m n hm, Nat.add_comm, more n m hn]
  · rintro rfl
    exact ⟨n, rfl, hn⟩

private theorem exec_iff (p : Program) (l : MemoryLayout) (call : Invocation) (s : State)
    (n : Nat) (h : Complete (run p l call.tag call.target call.args s n))
    (out : Except String (UInt64 × State)) :
    Exec p l call s out ↔ out = run p l call.tag call.target call.args s n :=
  finite_iff _ (run_more p l call s) n h out

private theorem execs_iff (p : Program) (l : MemoryLayout) (cs : List Invocation) (s : State)
    (n : Nat) (h : Complete (runInvocations p l cs s n)) (out : Except String RunResult) :
    Execs p l cs s out ↔ out = runInvocations p l cs s n :=
  finite_iff _ (list_more p l cs s) n h out

theorem exec_unique {p : Program} {l : MemoryLayout} {c : Invocation} {s : State}
    {a b : Except String (UInt64 × State)} (ha : Exec p l c s a) (hb : Exec p l c s b) :
    a = b := by
  obtain ⟨n, rfl, h⟩ := hb
  exact (exec_iff p l c s n h a).mp ha

theorem execs_unique {p : Program} {l : MemoryLayout} {cs : List Invocation} {s : State}
    {a b : Except String RunResult} (ha : Execs p l cs s a) (hb : Execs p l cs s b) :
    a = b := by
  obtain ⟨n, rfl, h⟩ := hb
  exact (execs_iff p l cs s n h a).mp ha

theorem length_exec_iff (p : Program) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (valid : l.valid = true)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) (out : Except String (UInt64 × State)) :
    Exec p l ⟨tag, 3, [x, sp]⟩ s out ↔ out = .ok (measured x, s) := by
  have eq := length_eq p l tag x sp s 50 (by decide) valid hp
  rw [← eq]
  exact exec_iff p l _ s 50 (by dsimp only; rw [eq]; intro h; cases h) out

theorem length_execs_iff (p : Program) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (valid : l.valid = true)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) (out : Except String RunResult) :
    Execs p l [⟨tag, 3, [x, sp]⟩] s out ↔ out = .ok ⟨#[measured x], s⟩ := by
  have eq : runInvocations p l [⟨tag, 3, [x, sp]⟩] s 50 = .ok ⟨#[measured x], s⟩ := by
    rw [runInvocations_cons _ _ _ _ _ _ valid]
    simp only [length_eq p l tag x sp s 50 (by decide) valid hp, bind, Except.bind,
      runInvocations_nil _ _ _ _ valid]
    rfl
  rw [← eq]
  exact execs_iff p l _ s 50 (by rw [eq]; intro h; cases h) out

-- A dynamic address appears only after the fixed diagnostic prefix.
private theorem access_complete (addr : UInt64) (width : Nat) :
    s!"out-of-bounds access at {addr} width {width}" ≠ "instruction budget exhausted" := by
  intro h
  have bad := congrArg String.toList h
  simp only [toString, String.toList_append, List.append_assoc] at bad
  exact (by decide : some 'o' ≠ some 'i') (congrArg List.head? bad)

private theorem checked {α : Type} (l : MemoryLayout) (addr : UInt64) (width : Nat)
    (k : Unit → Except String α) (h : Complete (k ())) :
    Complete (checkAccess l addr width >>= k) := by
  unfold checkAccess
  split
  · exact h
  · exact fun bad => access_complete addr width (Except.error.inj bad)

theorem get_exec_iff (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (hp : Decoder p getLL ∨ Decoder p getML ∨ Decoder p getHL)
    (input : ShortInput s src a b) (out : Except String (UInt64 × State)) :
    Exec p l ⟨tag, 2, [src, dst, sp]⟩ s out ↔ out = getShort l tag src dst a b s := by
  have eq := Get.get_eq p l tag src dst sp s a b 15 (by decide) hp input
  rw [← eq]
  apply exec_iff
  dsimp only
  rw [eq]
  by_cases valid : l.valid = true
  · simp only [getShort, valid, ↓reduceIte]
    apply checked
    split
    · apply checked
      intro h
      cases h
    · apply checked
      apply checked
      intro h
      cases h
  · simp only [getShort, valid]
    exact fun h => (by decide : "invalid memory layout" ≠ "instruction budget exhausted")
      (Except.error.inj h)

theorem decoder_exec {ll ml hl : Program} (hll : Decoder ll getLL) (hml : Decoder ml getML)
    (hhl : Decoder hl getHL) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (input : ShortInput s src a b) :
    let c := Invocation.mk tag 2 [src, dst, sp]
    SameOutcome (Exec ll l c s) (Exec ml l c s) (Exec hl l c s) :=
  ⟨getShort l tag src dst a b s, fun out =>
    ⟨get_exec_iff ll l tag src dst sp s a b (.inl hll) input out,
     get_exec_iff ml l tag src dst sp s a b (.inr (.inl hml)) input out,
     get_exec_iff hl l tag src dst sp s a b (.inr (.inr hhl)) input out⟩⟩

private theorem put_complete (l : MemoryLayout) (tag addr x : UInt64) (s : State) :
    Complete (putShort l tag addr x s) := by
  by_cases valid : l.valid = true
  · simp only [putShort, valid, ↓reduceIte]
    split
    · apply checked
      intro h
      cases h
    · apply checked
      apply checked
      intro h
      cases h
  · simp only [putShort, valid]
    exact fun h => (by decide : "invalid memory layout" ≠ "instruction budget exhausted")
      (Except.error.inj h)

private theorem complete_call {ll ml hl : Program} (link : Linked ll ml hl)
    (l : MemoryLayout) (c : Invocation) (s : State) (hc : Covered c) :
    Complete (run ll l c.tag c.target c.args s 50) := by
  cases hc with
  | length tag x sp =>
    by_cases valid : l.valid = true
    · dsimp only
      rw [length_eq _ _ _ _ _ _ _ (by decide) valid (.inl link.1.1)]
      intro h
      cases h
    · simp only [run, valid]
      exact fun h => (by decide : "invalid memory layout" ≠ "instruction budget exhausted")
        (Except.error.inj h)
  | put tag addr x sp small =>
    dsimp only
    rw [putLL_eq _ _ _ _ _ _ _ _ (by decide) link.1.2 small]
    exact put_complete _ _ _ _ _

private theorem complete_list {ll ml hl : Program} (link : Linked ll ml hl)
    (l : MemoryLayout) (cs : List Invocation) (hc : ∀ c ∈ cs, Covered c) (s : State) :
    Complete (runInvocations ll l cs s 50) := by
  by_cases valid : l.valid = true
  · induction cs generalizing s with
    | nil =>
      rw [runInvocations_nil _ _ _ _ valid]
      intro h
      cases h
    | cons c cs ih =>
      have first := complete_call link l c s (hc c (by simp))
      rw [runInvocations_cons _ _ _ _ _ _ valid]
      cases eq : run ll l c.tag c.target c.args s 50 with
      | error msg =>
        rw [eq] at first
        exact fun h => first (congrArg Except.error (Except.error.inj h))
      | ok out =>
        obtain ⟨w, next⟩ := out
        have rest := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) next
        simp only [bind, Except.bind]
        cases tail : runInvocations ll l cs next 50 with
        | error =>
          rw [tail] at rest
          exact rest
        | ok => intro h; cases h
  · simp only [runInvocations, valid]
    exact fun h => (by decide : "invalid memory layout" ≠ "instruction budget exhausted")
      (Except.error.inj h)

theorem fixture_exec {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (c : Invocation) (hc : Covered c) (s : State) :
    SameOutcome (Exec ll l c s) (Exec ml l c s) (Exec hl l c s) := by
  have a := complete_call link l c s hc
  obtain ⟨ab, bc⟩ := covered link l 50 (by decide) c hc s
  dsimp only at ab bc
  have b := ab ▸ a
  have third := bc ▸ b
  refine ⟨run ll l c.tag c.target c.args s 50, fun out => ?_⟩
  rw [exec_iff _ _ _ _ _ a, exec_iff _ _ _ _ _ b, exec_iff _ _ _ _ _ third, ab, bc]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem fixture_execs {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (cs : List Invocation) (hc : ∀ c ∈ cs, Covered c) (s : State) :
    SameOutcome (Execs ll l cs s) (Execs ml l cs s) (Execs hl l cs s) := by
  have a := complete_list link l cs hc s
  obtain ⟨ab, bc⟩ := calls (covered link l 50 (by decide)) cs hc s
  dsimp only at ab bc
  have b := ab ▸ a
  have third := bc ▸ b
  refine ⟨runInvocations ll l cs s 50, fun out => ?_⟩
  rw [execs_iff _ _ _ _ _ a, execs_iff _ _ _ _ _ b, execs_iff _ _ _ _ _ third, ab, bc]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end Silmaril.Machine.BNIL.Agreement.Proofs
