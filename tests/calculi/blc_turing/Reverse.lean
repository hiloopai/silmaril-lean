module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
public import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Thms
import Mathlib.Computability.Primrec.List

/-! An experimental blank-tape halting reduction for the parent Busy Beaver machines. -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.TuringExperiment

open Silmaril.Computability.BusyBeaver
open Turing (ListBlank Tape)

variable {states symbols : Nat}

local notation "State" => Fin (states + 1)
local notation "Symbol" => Fin (symbols + 1)

/-- A table encoding with Mathlib's finite-function representation. An entry is either
undefined or consists of a symbol to write, a Boolean for moving right, and a target state. -/
abbrev FiniteTable (states symbols : Nat) :=
  Fin (states + 1) → Fin (symbols + 1) → Option (Fin (symbols + 1) × Bool × Fin (states + 1))

/-- Encode a parent machine by its finite table. -/
def tableOf (m : Machine State Symbol) : FiniteTable states symbols :=
  fun q s => (m.transition q s).map fun i =>
    (i.write, (match i.move with | .left => false | .right => true), i.target)

-- In each stored half, the cell nearest the head comes first. The right half includes the head.
private abbrev Snapshot (states symbols : Nat) :=
  Fin (states + 1) × List (Fin (symbols + 1)) × List (Fin (symbols + 1))

private def next (table : FiniteTable states symbols) (c : Snapshot states symbols) :
    Option (Snapshot states symbols) :=
  (table c.1 c.2.2.headI).map fun (write, right, target) =>
    bif right then (target, write :: c.2.1, c.2.2.tail)
    else (target, c.2.1.tail, c.2.1.headI :: write :: c.2.2.tail)

private theorem primrec_next : Primrec₂ (@next states symbols) := by
  open Primrec in
  have lookup : Primrec fun p : FiniteTable states symbols × Snapshot states symbols =>
      p.1 p.2.1 p.2.2.2.headI :=
    fin_app.comp (fin_app.comp fst (fst.comp snd)) (list_headI.comp (snd.comp (snd.comp snd)))
  open Primrec in
  refine option_map lookup (Primrec₂.mk ?_)
  let Input := (FiniteTable states symbols × Snapshot states symbols) × (Symbol × Bool × State)
  have hl : Primrec fun p : Input => p.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hr : Primrec fun p : Input => p.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have hw : Primrec fun p : Input => p.2.1 := fst.comp snd
  have ht : Primrec fun p : Input => p.2.2.2 := snd.comp (snd.comp snd)
  refine (ht.pair (cond (fst.comp (snd.comp snd))
    ((list_cons.comp hw hl).pair (list_tail.comp hr))
    ((list_tail.comp hl).pair
      (list_cons.comp (list_headI.comp hl) (list_cons.comp hw (list_tail.comp hr)))))).of_eq ?_
  rintro ⟨_, _, move, _⟩
  cases move <;> rfl

private def blank : Snapshot states symbols := (default, [], [])

private def run (table : FiniteTable states symbols) (fuel : Nat) :
    Option (Snapshot states symbols) :=
  (fun o => o.bind (next table))^[fuel] (some blank)

/-- Search for the least attempted step by which the finite-table run has stopped. -/
def tableHaltTime (table : FiniteTable states symbols) : Part Nat :=
  Nat.rfind (PFun.lift fun fuel => (run table fuel).isNone)

theorem tableHaltTime_partrec : Partrec (@tableHaltTime states symbols) := by
  open Primrec in
  have hrun : Primrec₂ (@run states symbols) :=
    nat_iterate snd (const (some blank))
      (option_bind snd (primrec_next.comp (fst.comp (fst.comp fst)) snd).to₂).to₂
  have htest : Primrec₂ fun (t : FiniteTable states symbols) (n : Nat) => (run t n).isNone :=
    (Primrec.not.comp₂ (option_isSome.comp₂ hrun)).of_eq fun t n => by
      cases run t n <;> rfl
  exact Partrec.rfind htest.to_comp.partrec₂

private def observe (c : Config State Symbol) : State × Tape Symbol := (c.state, c.tape)

private def snapshotView (c : Snapshot states symbols) : State × Tape Symbol :=
  (c.1, Tape.mk' (ListBlank.mk c.2.1) (ListBlank.mk c.2.2))

private theorem step_view (m : Machine State Symbol) (c : Config State Symbol)
    (d : Snapshot states symbols) (h : observe c = snapshotView d) :
    (m.step c).map observe = (next (tableOf m) d).map snapshotView := by
  have hs : c.state = d.1 := congrArg Prod.fst h
  have ht : c.tape = Tape.mk' (ListBlank.mk d.2.1) (ListBlank.mk d.2.2) := congrArg Prod.snd h
  unfold Machine.step next tableOf
  rw [hs, ht, Tape.mk'_head, ListBlank.head_mk]
  cases m.transition d.1 d.2.2.headI with
  | none => rfl
  | some i =>
    cases i with
    | mk write move target =>
      cases move <;> simp [observe, snapshotView, Tape.write_mk', Tape.move_left_mk',
        Tape.move_right_mk', ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk]

private theorem run_view (m : Machine State Symbol) (n : Nat) :
    (m.runFrom n Machine.initial).map observe =
      (run (tableOf m) n).map snapshotView := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrun : run (tableOf m) (n + 1) = (run (tableOf m) n).bind (next (tableOf m)) :=
      Function.iterate_succ_apply' ..
    rw [m.runFrom_succ_last, hrun]
    cases hm : m.runFrom n Machine.initial <;> cases hd : run (tableOf m) n
    · rfl
    · simp [hm, hd] at ih
    · simp [hm, hd] at ih
    · exact step_view m _ _ (by simpa [hm, hd] using ih)

/-- The finite tape representation computes the parent's first-halt partial function.
The absolute head coordinate plays no role in a transition-table lookup. -/
theorem tableHaltTime_tableOf (m : Machine State Symbol) :
    tableHaltTime (tableOf m) = m.haltTime := by
  unfold tableHaltTime Machine.haltTime Machine.haltTimeFrom
  congr 1
  funext n
  have h := congrArg Option.isNone (run_view m n)
  simpa using congrArg Part.some h.symm

-- Use the same finite-function encoding as the definition of `Partrec`.
private def tableInput (table : FiniteTable states symbols) : Nat :=
  @Encodable.encode _ Primcodable.toEncodable table

private theorem exists_tableCode (states symbols : Nat) :
    ∃ c : Nat.Partrec.Code, ∀ table : FiniteTable states symbols,
      c.eval (tableInput table) = tableHaltTime table := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (tableHaltTime_partrec
    (states := states) (symbols := symbols))
  exact ⟨c, fun table => by simp [hc, tableInput, Encodable.encodek, Part.map_id']⟩

/-- Compile a finite table to a closed BLC word. One fixed search code serves every table
of the given positive dimensions. -/
noncomputable def compileTable (table : FiniteTable states symbols) : List Bool :=
  Compiler.compile (Classical.choose (exists_tableCode states symbols)) (tableInput table)

theorem compileTable_computable : Computable (@compileTable states symbols) :=
  Compiler.compile_computable.comp (Computable.const _) Computable.encode

/-- Every compiled table gives a complete closed word. -/
theorem compileTable_decodes (table : FiniteTable states symbols) :
    ∃ term, decode (compileTable table) = some term ∧ Closed term :=
  Compiler.compile_decodes _ _

private theorem compilerHalts_iff_wordHalts (word : List Bool) :
    Compiler.Halts word ↔ WordHalts word := by
  have translate (term : Term) : Compiler.toLambda term = toCSLib term := by
    induction term <;> simp [Compiler.toLambda, toCSLib, *]
  constructor
  · rintro ⟨term, decoded, closed, normal, reduces, nf⟩
    exact ⟨term, normal, decoded, closed, translate term ▸ reduces, nf⟩
  · rintro ⟨term, normal, decoded, closed, reduces, nf⟩
    exact ⟨term, decoded, closed, normal, (translate term).symm ▸ reduces, nf⟩

/-- The compiled word normalizes exactly when the original machine halts on a blank tape. -/
theorem compileTable_exact (m : Machine State Symbol) :
    WordHalts (compileTable (tableOf m)) ↔ m.haltTime.Dom := by
  rw [← compilerHalts_iff_wordHalts, compileTable, ← Compiler.compile_exact,
    Classical.choose_spec (exists_tableCode states symbols), tableHaltTime_tableOf]

end Silmaril.Calculi.BusyBeaver.BinaryLambda.TuringExperiment
