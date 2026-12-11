module

import Lean.Data.Json
import Silmaril.Logic.Lem.Library.Standard.Thms
meta import Silmaril.Logic.Lem.Library.Standard.Thms
import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
meta import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
meta import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical

/-! # Check all primitive equations after importing the entire library closure -/

open Silmaril.Logic.Lem Elaboration Library.Lists

private def outside : Unfoldr.Outside := fun _ _ _ _ => []

-- As in the checkpoint, the interpreter can store this function without
-- an evaluator. Neither the comparator nor the linker runs the claims.
@[extern "lem_test_no_unfoldr_evaluator"]
private def seed (old : List Core.TypeCtor) (D : Core.TypeModel) (δ : Core.TyEnv 2)
    (f : Recursion.Unfold.State δ → @Core.Val 2 D δ Recursion.Unfold.output)
    (x : Recursion.Unfold.State δ) : List (Recursion.Unfold.Item δ) :=
  Unfoldr.table outside old D δ f x

private def setup (u : Unfoldr.Supply outside) :
    (t : Surface.Target) → Standard.Prepared t → Indreln.Source.Comparison.Setup t
  | .hol, p => .overOrdered p (fun _ _ _ => []) (Unfoldr.adapterWith u .hol p.groups) rfl
  | t, p => .combined p (Unfoldr.adapterWith u t p.groups) rfl

private def check (t : Surface.Target) (ss : Sources)
    (profile : Standard.Profile t) (u : Unfoldr.Supply outside) : Check Lean.Json := do
  let fs ← parseSources ss
  match Standard.prepare t fs (profile := profile) with
  | .error e => .error e
  | .ok p =>
    let cfg := setup u t p
    match linkSourcesWith cfg.rules cfg.prepared.types cfg.hooks ss with
    | .error e => .error e
    | .ok d =>
      let b := d.development
      match Library.Adapter.verifyCatalogue? cfg.prepared cfg.incl b with
      | none => reject default "incomplete primitive catalogue in final world"
      | some _ => .ok (.mkObj [("files", Lean.toJson (b.order.map (·.filename))),
          ("jobs", Lean.toJson b.files.jobs.length),
          ("verified", Lean.toJson (Library.Adapter.symbols.map Library.Adapter.Symbol.key))])

private def verify (t : Surface.Target) (ss : Sources) :=
  check t ss { Tests.Standard.mathematical t with words? := some Tests.Words.release } ⟨seed, rfl⟩

private theorem verify_eq (t : Surface.Target) (ss : Sources) :
    verify t ss = check t ss { Standard.mathematical t with words? := some Library.Word.Configuration.release }
      ⟨Unfoldr.table outside, rfl⟩ := by
  unfold verify
  rw [Tests.Standard.mathematical_eq, Tests.Words.release_eq]
  rfl

public def main (args : List String) : IO Unit := do
  let dir :: files := args | throw (IO.userError "expected corpus directory and relative paths")
  let ss : Sources ← files.mapM fun (name : String) => do
    pure (name, ← IO.FS.readFile (System.FilePath.mk dir / name))
  let hol := Task.spawn fun _ => verify .hol ss
  let isa := Task.spawn fun _ => verify .isabelle ss
  let h ← IO.ofExcept (hol.get.mapError toString)
  let i ← IO.ofExcept (isa.get.mapError toString)
  IO.println (Lean.Json.mkObj [("hol", h), ("isabelle", i)]).compress
