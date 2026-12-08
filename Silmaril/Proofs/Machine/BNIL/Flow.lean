module

public import Silmaril.Machine.BNIL.VeIRTranslate
public import Silmaril.Proofs.Machine.BNIL.Action
public import Silmaril.Proofs.Machine.BNIL.Path
public import Silmaril.Proofs.Machine.BNIL.Scope

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan

/-- A path prefix can be prepended to any continuation from the destination.
    No termination assumption is needed to compose such prefixes. -/
def Reaches (c : Config) (label : String) (h : Heap) (dest : String) (out : Heap)
    (cost : Nat := 5) : Prop :=
  ∀ words n, BPath c.size (graph c) dest out words n →
    BPath c.size (graph c) label h words (n + cost)

variable {c : Config} {label middle dest : String} {h mid out : Heap}
  {a : Site} {b : Block} {ix i : Nat} {call : Invocation} {stmt : Stmt}
  {k l : Nat}

theorem Reaches.refl : Reaches c label h label h 0 := fun _ _ path => path

theorem Reaches.trans (first : Reaches c label h middle mid k)
    (rest : Reaches c middle mid dest out l) : Reaches c label h dest out (k + l) := by
  intro words n path
  rw [Nat.add_comm k l, ← Nat.add_assoc]
  exact first words (n + l) (rest words n path)

theorem Reaches.mono (reach : Reaches c label h dest out k)
    (le : k ≤ l) : Reaches c label h dest out l :=
  fun words n path => (reach words n path).mono (Nat.add_le_add_left le n)

theorem reaches_jump {exit : Exit} (mem : (label, exit) ∈ graph c)
    (eval : exit.eval c.size h = .ok (.jump dest out)) : Reaches c label h dest out 1 :=
  fun _ _ path => .jump mem eval path

theorem boot_mem (c : Config) : ("boot", Exit.jump (boot c) (invokeLabel 0)) ∈ graph c :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inl List.mem_cons_self)))

theorem trapped_mem (c : Config) : ("trap", trapped c) ∈ graph c :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (by simp))))

theorem finish_mem (c : Config) : (invokeLabel c.calls.length, finish c) ∈ graph c :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (by simp))))

theorem invoke_mem (get : c.calls[i]? = some call) :
    (invokeLabel i, invokeExit c i call) ∈ graph c := by
  refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr ?_)))
  exact List.mem_map.mpr ⟨(call, i), List.mem_zipIdx_iff_getElem?.mpr get, rfl⟩

theorem block_mem (cov : Covered c a) (mem : b ∈ (a.fn c).blocks) :
    ∀ item ∈ blockGraph c a b, item ∈ graph c := by
  intro item here
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a, cov.mem, ?_⟩))
  exact List.mem_flatMap.mpr ⟨b, by simpa using mem, here⟩

theorem term_mem (cov : Covered c a) (mem : b ∈ (a.fn c).blocks) :
    ∀ item ∈ termGraph c a b, item ∈ graph c :=
  fun item here => block_mem cov mem item (List.mem_append.mpr (.inr here))

theorem stmt_mem (cov : Covered c a) (mem : b ∈ (a.fn c).blocks) (get : b.body[ix]? = some stmt) :
    ∀ item ∈ (stmtAction c a b.label ix stmt).blocks (a.point b.label ix), item ∈ graph c := by
  intro item here
  refine block_mem cov mem item (List.mem_append.mpr (.inl ?_))
  exact List.mem_flatMap.mpr ⟨(stmt, ix), List.mem_zipIdx_iff_getElem?.mpr get, here⟩

/-- Each successful guard advances to the next test. A failing guard takes
    the trap edge before evaluating the remaining tests or committing writes. -/
theorem action_reaches {action : Action}
    (mem : ∀ item ∈ action.blocks label, item ∈ graph c)
    (eval : act c.size h action = .ok (dest, out)) :
    Reaches c label h dest out (action.guards.length + 1) := by
  obtain ⟨guards, writes, next⟩ := action
  induction guards generalizing label with
  | nil =>
    cases commit : evalWrites c.size h h writes with
    | error => simp [act, guardsEval, commit, bind, Except.bind] at eval
    | ok after =>
      simp only [act, guardsEval, commit, bind, Except.bind, pure, Except.pure, ite_true,
        Except.ok.injEq, Prod.mk.injEq] at eval
      obtain ⟨rfl, rfl⟩ := eval
      exact reaches_jump (mem _ List.mem_cons_self)
        (by simp [Exit.eval, commit, bind, Except.bind, pure, Except.pure])
  | cons test rest ih =>
    have here : (label, Exit.test test (label ++ "_") "trap") ∈ graph c :=
      mem _ List.mem_cons_self
    cases read : test.eval h with
    | error => simp [act, guardsEval, read, bind, Except.bind] at eval
    | ok bit =>
      by_cases yes : (bit != 0) = true
      · have advance : Reaches c label h (label ++ "_") h 1 :=
          reaches_jump here (by simp [Exit.eval, read, yes, bind, Except.bind, pure, Except.pure])
        refine (advance.trans (ih (fun item tail => mem item (List.mem_cons_of_mem _ tail)) ?_)).mono
          (by simp only [List.length_cons]; omega)
        simpa only [act, guardsEval, read, bind, Except.bind, yes, ite_true] using eval
      · simp only [act, guardsEval, read, bind, Except.bind, yes, ite_false, pure, Except.pure,
          Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq] at eval
        obtain ⟨rfl, rfl⟩ := eval
        exact (reaches_jump here
          (by simp [Exit.eval, read, yes, bind, Except.bind, pure, Except.pure])).mono
            (Nat.succ_le_succ (Nat.zero_le _))

theorem stmt_reaches (cov : Covered c a) (mem : b ∈ (a.fn c).blocks) (get : b.body[ix]? = some stmt)
    (eval : act c.size h (stmtAction c a b.label ix stmt) = .ok (dest, out)) :
    Reaches c (a.point b.label ix) h dest out :=
  (action_reaches (stmt_mem cov mem get) eval).mono
    (by cases stmt <;> simp [stmtAction, callAction])

end Silmaril.Proofs.Machine.BNIL.Simulation
