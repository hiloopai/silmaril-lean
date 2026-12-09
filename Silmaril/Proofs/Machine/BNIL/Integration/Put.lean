module

public import Silmaril.Machine.BNIL.Integration.Defs
import Silmaril.Machine.BNIL.Ninja.Thms

/-! Adequacy of the decoded direct stores. Three source blocks suffice,
even when either store faults. -/

namespace Silmaril.Machine.BNIL.Integration.Proofs

open Ninja

private inductive Tier where
  | ll | ml | hl

private def Tier.fn : Tier → Routine
  | .ll => putLL
  | .ml => putML
  | .hl => putHL

private def Tier.mid : Tier → Nat
  | .hl => 3
  | _ => 4

private def branch (b : Bool) (yes no : Nat) := if truth b != 0 then yes else no

private def Tier.second (x : UInt64) : Tier → Nat
  | .hl => branch (decide (x > 16383)) 4 5
  | _ => branch (decide (x ≤ 16383)) 5 13

private def cursor (t : Tier) (addr x sp : UInt64) (prev pc : Nat) : Cursor :=
  ⟨t.fn, pc, some prev, bindArgs t.fn [addr, x, sp]⟩

private theorem first (t : Tier) (src : Lift) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (hp : src.functions[0]? = some t.fn) :
    outcome? src l ⟨tag, 0, [addr, x, sp]⟩ s 3 =
      Witness.follow src l tag 2
        (.active (cursor t addr x sp 0 (branch (decide (mask 64 x ≤ 127)) 1 t.mid))) s := by
  simp only [outcome?, start, hp]
  cases t <;> rfl

private theorem second (t : Tier) (src : Lift) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (hx : x ≤ 16383) :
    Witness.follow src l tag 2 (.active (cursor t addr x sp 0 t.mid)) s =
      Witness.follow src l tag 1 (.active (cursor t addr x sp t.mid 5)) s := by
  have h : t.second (mask 64 x) = 5 := by
    rw [show mask 64 x = x from UInt64.and_neg_one]
    cases t <;> simp only [Tier.second, decide_eq_true hx,
      decide_eq_false (UInt64.not_lt.mpr hx)] <;> rfl
  rw [← h]
  cases t <;> rfl

/-- The suffix of a direct-return block can finish from any memory.
A successful store may change the state, but preserves the scalar environment. -/
private def Returns (src : Lift) (l : MemoryLayout) (tag : UInt64) (n : Nat)
    (fn : Routine) (pc : Nat) (exit : Exit) (v : Vars) (is : List Instruction) : Prop :=
  ∀ s, (do
    match ← Witness.body l tag v s is with
    | .error msg => return (Except.error msg : Except String (UInt64 × State))
    | .ok (v', s') =>
      let next ← depart src fn pc v' exit
      Witness.follow src l tag n next s').isSome = true

variable {src : Lift} {l : MemoryLayout} {tag : UInt64} {n pc : Nat} {fn : Routine}
  {exit : Exit} {v w : Vars} {rest : List Instruction}

private theorem assign {i : Instruction} (h : ∀ s, i.step l tag v s = .ok (w, s))
    (tail : Returns src l tag n fn pc exit w rest) :
    Returns src l tag n fn pc exit v (i :: rest) := by
  intro s
  rw [Witness.body, h]
  exact tail s

private theorem store {bytes : Nat} {a e : Scalar}
    (ready : Witness.ready v (.store bytes a e) = true)
    (tail : Returns src l tag n fn pc exit v rest) :
    Returns src l tag n fn pc exit v (.store bytes a e :: rest) := by
  intro s
  rw [Witness.body, Instruction.step, ready]
  cases a.pureEval v with
  | error => rfl
  | ok address =>
    cases e.eval v l tag s with
    | error => rfl
    | ok pair =>
      simp only [bind, Except.bind]
      cases checkAccess l address bytes with
      | error => rfl
      | ok => exact tail _

private def Tier.one : Tier → Basic
  | .ll => putLL.blocks[1]
  | .ml => putML.blocks[1]
  | .hl => putHL.blocks[1]

private def Tier.two : Tier → Basic
  | .ll => putLL.blocks[3]
  | .ml => putML.blocks[3]
  | .hl => putHL.blocks[4]

private theorem Returns.follow {b : Basic} {prev : Nat}
    (found : fn.blocks.find? (·.label == pc) = some b)
    (empty : b.phis = [])
    (ret : Returns src l tag n fn pc b.exit v b.body) (s : State) :
    (Witness.follow src l tag (n + 1) (.active ⟨fn, pc, some prev, v⟩) s).isSome = true := by
  simp only [Witness.follow, found, bind, Option.bind, empty]
  exact ret s

set_option maxHeartbeats 500000 in
private theorem two (t : Tier) (src : Lift) (l : MemoryLayout) (tag addr x sp : UInt64) :
    Returns src l tag 0 t.fn 5 t.two.exit (bindArgs t.fn [addr, x, sp]) t.two.body := by
  cases t
  case hl =>
    apply store rfl
    apply store rfl
    intro state
    rfl
  -- LLIL and MLIL compute three locals before the first store and
  -- one before the second. The final assignment and exit reduce directly.
  all_goals
    refine assign (fun _ => rfl) ?_
    refine assign (fun _ => rfl) ?_
    refine assign (fun _ => rfl) ?_
    apply store rfl
    refine assign (fun _ => rfl) ?_
    apply store rfl
    intro state
    rfl

private theorem finish (t : Tier) (src : Lift) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (hp : src.functions[0]? = some t.fn) (hx : x ≤ 16383) :
    (outcome? src l ⟨tag, 0, [addr, x, sp]⟩ s 3).isSome = true := by
  have mask64 : mask 64 x = x := UInt64.and_neg_one
  rw [first _ _ _ _ _ _ _ _ hp, mask64]
  by_cases h : x ≤ 127
  · rw [decide_eq_true h]
    have ret : Returns src l tag 1 t.fn 1 t.one.exit
        (bindArgs t.fn [addr, x, sp]) t.one.body := by
      cases t <;> apply store rfl <;> intro s <;> rfl
    exact ret.follow (by cases t <;> rfl) (by cases t <;> rfl) s
  · rw [decide_eq_false h]
    change (Witness.follow src l tag 2 (.active (cursor t addr x sp 0 t.mid)) s).isSome = true
    rw [second _ _ _ _ _ _ _ _ hx]
    have ret := two t src l tag addr x sp
    exact ret.follow (by cases t <;> rfl) (by cases t <;> rfl) s

public theorem put_exists (src : Ninja.Lift) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (hx : x ≤ 16383)
    (hp : src.functions[0]? = some putLL ∨ src.functions[0]? = some putML ∨
      src.functions[0]? = some putHL) :
    ∃ out, Ninja.Exec src l ⟨tag, 0, [addr, x, sp]⟩ s out := by
  obtain ⟨t, ht⟩ : ∃ t : Tier, src.functions[0]? = some t.fn := by
    rcases hp with h | h | h
    · exact ⟨.ll, h⟩
    · exact ⟨.ml, h⟩
    · exact ⟨.hl, h⟩
  obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp (finish t src l tag addr x sp s ht hx)
  exact ⟨out, exec_iff.mpr ⟨3, ho⟩⟩

end Silmaril.Machine.BNIL.Integration.Proofs
