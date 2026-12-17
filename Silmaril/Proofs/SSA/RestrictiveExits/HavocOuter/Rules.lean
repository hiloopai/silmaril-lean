module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Rules
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Outer
public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Selection

/-! Test each selected outer calculus. Fork cancellation passes the
child's final counters to the continuation. Fork past a total prefix
preserves an unconditional signal. Lock round trips preserve every counter. -/

@[expose] public section
noncomputable section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy} {eager : Bool}

local notation "I" => model 𝔸
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

omit [Infinite 𝔸] in
private theorem followed {X Y : Type} {f : Cmd 𝔸 X} {s : State 𝔸} (h : Has f s) :
    seq f (fun _ => signal (X := Y)) s = signal s := by
  apply Ans.ext
  · funext b y
    simp [seq, signal, Ans.bind]
  · simpa only [Has, seq, signal, Ans.bind, and_true, eq_iff_iff, iff_true] using h

variable {L : LTyR (thr 𝔸).parts Γ l} {r s : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ}
  {ε δ : Fx}

private theorem exchange (d : LawOn (eff 𝔸) (ax 𝔸) D (Locks.allowed eager) true L r s P)
    (dr : D (.reg .part L r P ε)) (ds : D (.reg .part L s P δ)) :
    Holds (.live eager) (.eqReg false L r s P) := by
  cases d with
  | forkJoin i =>
    cases eager
    · exact (i.1 rfl).elim
    · intro _ γ z n u h
      refine (rules (σ := .live true) dr γ z n u h).equal ?_
      simp only [test, Schedule.spawn, Schedule.thread, test_wk (𝔸 := 𝔸), skipNew, test_wait]
  | forkFirst i =>
    cases eager
    · exact (i.2 rfl).elim
    · intro _ γ z n u h
      refine (rules (σ := .live true) dr γ z n u h).equal ?_
      simp only [test, Schedule.spawn, Schedule.thread, test_wk (𝔸 := 𝔸), test_ren,
        (I).renEnv_lift, (I).renEnv_wk, skipNew, wait_seq]
      congr 1
      funext y
      rw [test_wait]
  | newlockDestroy =>
    intro _ γ z n u h
    refine (rules (σ := .live eager) dr γ z n u h).equal ?_
    simp only [test, Schedule.thread, Std.val_var_z, test_wk (𝔸 := 𝔸)]
    rw [eraseAlloc _ _ h.box.choose_spec.heap, test_wait]
  | acquireRelease =>
    exact fun _ γ z n u h => (rules (σ := .live eager) dr γ z n u h).equal
      (Locks.roundtrip _ _ (test_wait ..) (Locks.whole h))
  | acquireAcquire =>
    exact fun _ γ z n u h => (rules (σ := .live eager) dr γ z n u h).equal
      (Locks.two_locks _ _ _ (test_wait ..))
  | joinJoin | detachFork | detachJoin | detachDetach | detachNewlock
  | detachAcquire | detachRelease | detachDestroy =>
    exact fun _ γ z n u h => (rules (σ := .live eager) dr γ z n u h).equal rfl
  | forkFork i =>
    cases eager
    · exact fun _ γ z n u h => (rules (σ := .live false) dr γ z n u h).equal rfl
    · exact (i.1 rfl).elim
  | forkPast i _ _ _ _ _ t =>
    cases eager
    · intro _ γ z n u h
      refine (rules (σ := .live false) dr γ z n u h).equal ?_
      rw [Std.star_comm] at h
      obtain ⟨v, _, j⟩ := h.unframe
      exact (followed ((rules (σ := .live false) t γ v n u j).has trivial)).symm
    · exact (i.2 rfl).elim
  | _ =>
    apply rules
    refine CDer.law' ?_ dr ds
    rule_by_tag SSA.Ref.CLaw <;> assumption

theorem outer {j : CJudg T (eff 𝔸)}
    (d : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (Locks.allowed eager) j) :
    Holds (.live eager) (inner j) := by
  induction d with
  | base h => exact rules h
  | @step X c j nl a h ih =>
    by_cases ni : c = .roInv
    · subst c
      have k := (Der.step nl a h).pinned
      cases a
      exact rules k
    · exact core nl ni (Arguments.lower nl (a.mono ih))
  | law t h k => exact exchange t h k

end SSA.HeapTest.Depth
