module

import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked
import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import tests.lem.standard.Logical
import tests.lem.library.words.Logical
meta import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked
meta import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
meta import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
meta import tests.lem.standard.Logical
meta import tests.lem.library.words.Logical

/-! # Identify both predicate jobs through the guarded list adapter

Link only. Never apply the mathematical operations or run claims.
-/

open Silmaril.Logic.Lem Indreln Library.Lists

private def outside : Unfoldr.Outside := fun _ _ _ _ => []

-- This interpreter-only supply stores the function. It has no evaluator.
@[extern "lem_test_no_unfoldr_evaluator"]
private def atSeed (prior : List Core.TypeCtor) (T : Core.TypeModel)
    (δ : Core.TyEnv 2) (f : Recursion.Unfold.State δ → @Core.Val 2 T δ Recursion.Unfold.output)
    (x : Recursion.Unfold.State δ) : List (Recursion.Unfold.Item δ) :=
  Unfoldr.table outside prior T δ f x

private def supply : Unfoldr.Supply outside := ⟨atSeed, rfl⟩

private def setup (u : Unfoldr.Supply outside) :
    (t : Surface.Target) → Standard.Prepared t → Source.Comparison.Setup t
  | .hol, p => .overOrdered p (fun _ _ _ => []) (Unfoldr.adapterWith u .hol p.groups) rfl
  | t, p => .combined p (Unfoldr.adapterWith u t p.groups) rfl

/-- The original text, policy, development and four lookups are shared
by the acceptance and output assertions. -/
private def Recovered (t : Surface.Target) (ss : Elaboration.Sources)
    (profile : Standard.Profile t) (u : Unfoldr.Supply outside) : Prop :=
  ∃ fs, Elaboration.parseSources ss = .ok fs ∧
    ∃ p, Standard.prepare t fs (profile := profile) = .ok p ∧
      let cfg := setup u t p
      ∃ b, Elaboration.linkSourcesWith cfg.rules cfg.prepared.types cfg.hooks ss = .ok b ∧
        Examples.Arithmetic.Outputs b.development.world

private def recover (t : Surface.Target) (ss : Elaboration.Sources)
    (profile : Standard.Profile t) (u : Unfoldr.Supply outside) :
    Elaboration.Check (PLift (Recovered t ss profile u)) :=
  match parsed : Elaboration.parseSources ss with
  | .error e => .error e
  | .ok fs =>
    match ready : Standard.prepare t fs (profile := profile) with
    | .error e => .error e
    | .ok p =>
      let cfg := setup u t p
      match ok : Elaboration.linkSourcesWith cfg.rules cfg.prepared.types cfg.hooks ss with
      | .error e => .error e
      | .ok b =>
        match Examples.Arithmetic.linkedFiles? cfg (Elaboration.linkSourcesWith_files ok) with
        | none => Elaboration.reject default "different final predicate jobs"
        | some c => .ok ⟨fs, parsed, p, ready, b, ok, Examples.Arithmetic.Found.outputs cfg c⟩

private def verifyArithmetic (t : Surface.Target) (ss : Elaboration.Sources) :
    Elaboration.Check (PLift (Recovered t ss
      { Standard.mathematical t with words? := some Library.Word.Configuration.release }
      ⟨Unfoldr.table outside, rfl⟩)) :=
  (recover t ss { Tests.Standard.mathematical t with words? := some Tests.Words.release } supply).map
    fun ⟨h⟩ => ⟨by rw [Tests.Standard.mathematical_eq, Tests.Words.release_eq] at h; exact h⟩

public def main (args : List String) : IO Unit := do
  let name :: paths := args | throw (IO.userError "expected target and sources")
  let t ← match name with
    | "hol" => pure Surface.Target.hol
    | "isabelle" => pure Surface.Target.isabelle
    | _ => throw (IO.userError "unknown target")
  let sources ← paths.mapM fun (path : String) => do pure (path, ← IO.FS.readFile path)
  match verifyArithmetic t sources with
  | .error e => throw (IO.userError (toString e))
  | .ok _ => IO.println s!"{name} reconstructed both final predicates from {sources.length} original files."
