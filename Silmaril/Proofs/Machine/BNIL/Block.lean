module

public import Silmaril.Machine.BNIL.VeIRBlock
public import Silmaril.Proofs.Machine.BNIL.Code

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL.VeIRCore
open Silmaril.Machine.BNIL.VeIR.Plan

/-- All writes are staged in registers. The heaps specify the effect of
    committing those writes in order, with the addresses checked in bounds. -/
private inductive Ready (label : String) (n : Nat) (s : State) (size : Nat) :
    Heap → Heap → List (Ref × Ref) → Prop where
  | nil {h} : Ready label n s size h h []
  | cons {h final a v i x rest} (fa : Fresh label n a) (fv : Fresh label n v)
      (ra : s.integer w64 a = .ok i) (rv : s.integer w64 v = .ok x)
      (bound : i.toNat < size)
      (tail : Ready label n s size (h.put i.toNat x) final rest) :
      Ready label n s size h final ((a, v) :: rest)

variable {size : Nat} {h start final : Heap} {s : State}

private theorem Ready.keep {label : String} {n m : Nat} {t : State} {refs : List (Ref × Ref)}
    (r : Ready label n s size start final refs)
    (preserves : Keeps label n s t) (le : n ≤ m) :
    Ready label m t size start final refs := by
  induction r with
  | nil => exact .nil
  | cons fa fv ra rv bound _ ih =>
    exact .cons (fa.mono le) (fv.mono le) (preserves.integer fa ra) (preserves.integer fv rv)
      bound ih

private theorem compileWords_sound (label : String) (n : Nat) (es : List Word)
    {words : List UInt64} (rep : Represents s size h) (ok : es.mapM (Scalar.eval h) = .ok words) :
    let c := compileWords label n es
    ∃ t, c.body.foldlM execInstruction s = .ok t ∧ n ≤ c.next ∧ Keeps label n s t ∧
      c.refs.length = words.length ∧ c.refs.mapM (t.integer w64) = .ok words := by
  induction es generalizing s words n with
  | nil =>
    change Except.ok [] = (Except.ok words : Except String _) at ok
    cases ok
    exact ⟨s, rfl, Nat.le_refl n, fun _ _ => rfl, rfl, rfl⟩
  | cons e es ih =>
    rw [List.mapM_cons] at ok
    cases he : e.eval h with
    | error => simp [he, bind, Except.bind] at ok
    | ok v =>
      cases ht : es.mapM (Scalar.eval h) with
      | error => simp [he, ht, bind, Except.bind] at ok
      | ok vs =>
        simp only [he, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
        subst words
        obtain ⟨t, run, rep', le, keep, fresh, read⟩ := compile_sound e label n rep he
        obtain ⟨u, run', le', keep', len, reads⟩ := ih (e.compile label n).next rep' ht
        simp only [compileWords]
        refine ⟨u, ?_, Nat.le_trans le le', keep.trans keep' le, ?_, ?_⟩
        · rw [List.foldlM_append, run]
          exact run'
        · simp only [List.length_cons, len]
        · rw [List.mapM_cons, keep'.integer fresh read, reads]
          rfl

private theorem compileWrites_sound (label : String) (n : Nat) (writes : List Write)
    (rep : Represents s size h) (ok : evalWrites size h start writes = .ok final) :
    let c := compileWrites label n writes
    ∃ t, c.body.foldlM execInstruction s = .ok t ∧ Represents t size h ∧
      n ≤ c.next ∧ Keeps label n s t ∧ Ready label c.next t size start final c.refs := by
  induction writes generalizing s start n with
  | nil =>
    change Except.ok start = (Except.ok final : Except String _) at ok
    cases ok
    exact ⟨s, rfl, rep, Nat.le_refl n, fun _ _ => rfl, .nil⟩
  | cons av writes ih =>
    obtain ⟨a, v⟩ := av
    rw [evalWrites] at ok
    cases ha : a.eval h with
    | error => simp [ha, bind, Except.bind] at ok
    | ok i =>
      cases hv : v.eval h with
      | error => simp [ha, hv, bind, Except.bind] at ok
      | ok x =>
        by_cases bound : i.toNat < size
        · simp only [ha, hv, bound, ite_true, bind, Except.bind] at ok
          obtain ⟨t, ra, repa, lea, ka, fa, geta⟩ := compile_sound a label n rep ha
          obtain ⟨u, rv, repv, lev, kv, fv, getv⟩ :=
            compile_sound v label (a.compile label n).next repa hv
          obtain ⟨z, rz, repz, lez, kz, tail⟩ :=
            ih (v.compile label (a.compile label n).next).next repv ok
          simp only [compileWrites]
          refine ⟨z, ?_, repz, Nat.le_trans lea (Nat.le_trans lev lez),
            ka.trans (kv.trans kz lev) lea, .cons (fa.mono (Nat.le_trans lev lez)) (fv.mono lez)
              ((kv.trans kz lev).integer fa geta) (kz.integer fv getv) bound tail⟩
          rw [List.foldlM_append, List.foldlM_append, ra]
          simp only [bind, Except.bind, rv, rz]
        · simp [ha, hv, bound, bind, Except.bind, throw] at ok

private theorem compileStores_sound (label : String) (n : Nat) (refs : List (Ref × Ref))
    (rep : Represents s size start) (ready : Ready label n s size start final refs) :
    ∃ t, (compileStores label n refs).foldlM execInstruction s = .ok t ∧
      Represents t size final := by
  induction refs generalizing start s n with
  | nil =>
    cases ready
    exact ⟨s, rfl, rep⟩
  | cons av refs ih =>
    cases ready with
    | cons fa fv ra rv bound tail =>
      obtain ⟨t, run, rep', keep⟩ := storeCode_sound label n rep fa fv ra rv bound
      obtain ⟨u, run', rep''⟩ := ih (n + 1) rep' (tail.keep keep (Nat.le_succ n))
      refine ⟨u, ?_, rep''⟩
      rw [compileStores, List.foldlM_append, run]
      exact run'

/-- A jump leaves the new arena and a branch to the selected successor.
    A return leaves the complete wire in the terminator's SSA operands. -/
def ExitResult (size : Nat) (s : State) (term : Terminator) : Outcome → Prop
  | .jump dst h' =>
    Represents s size h' ∧
      (term = .br ⟨dst, []⟩ ∨ ∃ c y n b, term = .condBr c ⟨y, []⟩ ⟨n, []⟩ ∧
        s.integer w1 c = .ok b ∧ (if b != 0 then y else n) = dst)
  | .ret words =>
    ∃ refs, term = .ret refs ∧ refs.length = words.length ∧
      refs.mapM (s.integer w64) = .ok words

theorem emitBlock_sound {label : String} {exit : Exit} {out : Outcome}
    (rep : Represents s size h) (ok : exit.eval size h = .ok out) :
    ∃ t, (emitBlock label exit).body.toList.foldlM execInstruction s = .ok t ∧
      ExitResult size t (emitBlock label exit).term out := by
  cases exit with
  | jump writes dest =>
    cases he : evalWrites size h h writes with
    | error => simp [Exit.eval, he, bind, Except.bind] at ok
    | ok final =>
      simp only [Exit.eval, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
      subst out
      obtain ⟨t, read, rep', _, _, ready⟩ := compileWrites_sound label 0 writes rep he
      obtain ⟨u, run, rep''⟩ := compileStores_sound label _ _ rep' ready
      refine ⟨u, ?_, rep'', Or.inl rfl⟩
      simp only [emitBlock, compileExit, List.toList_toArray, List.foldlM_append, read]
      exact run
  | test cond yes no =>
    cases he : cond.eval h with
    | error => simp [Exit.eval, he, bind, Except.bind] at ok
    | ok b =>
      simp only [Exit.eval, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
      subst out
      obtain ⟨t, run, rep', _, _, _, read⟩ := compile_sound cond label 0 rep he
      refine ⟨t, ?_, rep', Or.inr ⟨_, yes, no, b, rfl, read, rfl⟩⟩
      simpa only [emitBlock, compileExit, List.toList_toArray] using run
  | ret words =>
    cases he : words.mapM (Scalar.eval h) with
    | error => simp [Exit.eval, he, bind, Except.bind] at ok
    | ok vals =>
      simp only [Exit.eval, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
      subst out
      obtain ⟨t, run, _, _, len, read⟩ := compileWords_sound label 0 words rep he
      refine ⟨t, ?_, _, rfl, len, read⟩
      simpa only [emitBlock, compileExit, List.toList_toArray] using run

end Silmaril.Proofs.Machine.BNIL.Simulation
