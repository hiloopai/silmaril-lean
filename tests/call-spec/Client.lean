module

import Silmaril.SSA.CallSpec.Thms
import Silmaril.Numeric.JulianDate.Thms

/-! Typed calls in Neel Krishnaswami's λ_iter. See NOTICES/KrishnaswamiSSA. -/

open Silmaril.Semantics.CallSpec Silmaril.Numeric.JulianDate
open Silmaril.Logic.Hoare.Typed Silmaril.Logic.Hoare.CallSpec
open Silmaril.SSA.CallSpec

-- A plain Lean function and a selected pure SSA term satisfy the same contract.
example : TotalCorrectness execution.logic {x | (spec Operation.encode).pre x}
    encode? (spec Operation.encode).post :=
  (total_iff _ _).mpr encode_correct

example : TotalCorrectness ((select (model encode? ∅)).logic execution.logic)
    (i := .base .arg) (o := .base .result)
    {x | (spec Operation.encode).pre x} applyArg (spec Operation.encode).post :=
  (applyArg_total_iff encode? ∅ _).mpr encode_correct

-- The same rule covers a store transformer with an ordinary status return.
example (p : Split Nat) : TotalCorrectness execution.logic
    {x | ((spec Operation.encode).out p).pre x} (split p) ((spec Operation.encode).out p).post :=
  (total_iff _ _).mpr (split_correct p)

-- The oracle chooses any allowed second. A singleton pins a deterministic replay.
example (s : Int) : (s, now s) ∈ outcomes now {s} :=
  (mem_outcomes _ _ _ _).mpr ⟨rfl, rfl⟩

example (allowed : Set Int) (s : Int) (trace : List Event) (x : Stamp)
    (h : (s, (trace, x)) ∈ outcomes now allowed) :
    s ∈ allowed ∧ trace = [.clock s] ∧ x.Valid ∧ encode? x = some (epoch + s) := by
  obtain ⟨ok, e⟩ := (mem_outcomes now allowed _ _).mp h
  have post := now_correct s trivial
  rw [← e] at post
  exact ⟨ok, post.2, post.1⟩

example : ¬(outcomes now ∅).Nonempty := by simp [outcomes_nonempty_iff]

-- The same contract can also be run with an optional output cell.
example (q : ClockOutput Nat) : TotalCorrectness execution.logic
    {x | ((spec Operation.now).out q).pre x} (nowInto q) ((spec Operation.now).out q).post :=
  (total_iff _ _).mpr (nowInto_correct q)

example (s : Int) (m : Nat → Int) : nowInto ⟨none⟩ (s, m) = (now s, m) := rfl

example (s : Int) (m : Nat → Int) (k : Nat) :
    (nowInto ⟨some k⟩ (s, m)).2 k = s := by simp [nowInto_cell]

open Silmaril.Logic.Hoare

-- One certificate with heterogeneous interfaces. Each branch uses a concrete proof.
private def calendar : Operation → Transport.Sentence (Transport.System.of execution.logic)
  | .encode => sentence (spec Operation.encode) encode?
  | .fromUnix => sentence (spec Operation.fromUnix) fromUnix
  | .now => sentence (spec Operation.now) now

private instance : Bundle.Valid calendar where
  get
    | .encode => (sentence_iff _ _).mpr encode_correct
    | .fromUnix => (sentence_iff _ _).mpr fromUnix_correct
    | .now => (sentence_iff _ _).mpr now_correct

example (pick : Nat → Operation) : Bundle.Valid (calendar ∘ pick) :=
  Bundle.Valid.rekey inferInstance pick

-- A family of layouts can instead use the same plain bundle API as prefix grammars.
example : Bundle.Valid (entries (split (L := Nat)) (fun p => (spec Operation.encode).out p)) :=
  (entries_iff _ _).mpr split_correct
