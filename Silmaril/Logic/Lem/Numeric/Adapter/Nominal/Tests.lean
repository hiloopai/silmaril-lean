module

import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Thms
meta import Silmaril.Logic.Lem.Numeric.Adapter.Defs
import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
meta import Silmaril.Logic.Lem.Datatype.Adapter.Patterns

/-! # Specialization through linked nominal heads and transparent aliases -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Tests
open Elaboration

private def lib := ("base.lem", "
  module A = struct
    type box ''w 'a = Box of vector 'a ''w
    type payload 'a ''w = box ''w 'a
    type marker = | Flag
  end
  module B = struct
    type box ''w 'a = Box of vector 'a ''w
    type marker = | Flag
  end
")

-- The signature of pass fixes Base.A.box before the open of Base.B.
-- The pattern also observes the vector stored by the symbolic constructor.
private def ok := ("use.lem", "
  import Base module Q = Base.A open Q
  val pack : forall 'a ''w. vector 'a ''w -> payload 'a ''w
  let pack v = Box v
  val pass : forall ''w. box ''w bool -> vector bool ''w -> vector bool ''w
  open Base.B
  let pass tag v = v
  let v = [|false;true|]
  val x : Q.payload bool 2 let x = pack v
  val read : Q.payload bool 2 -> bool
  let read z = match z with Q.Box ys -> (ys.[1 .. 2]).[0] end
  assert observed : read x
  assert q : (pass (pack v) v).[1]
  assert r : (pass (Q.Box v) v).[0]
  type cell = <| xs : vector bool 2 |>
  let fields = <| xs = v |>
  assert stored : fields.xs.[1]
")

private def path (m : String) (names : List String) : Surface.Path :=
  ⟨⟨default, m⟩, names.map fun x => ⟨default, x⟩⟩

-- Specialize a constructor through the same public interface as a numeric
-- function, then unpack it with a consumer compiled from source.
private def observeImport {t D r fs} (dev : DevelopmentWith r D fs)
    (inc : (rules t D).Included r) : Check Bool := do
  let op := path "Base" ["A", "Box"]
  let vec := Vector.vec (.bool : Core.Ty 0) 2
  let ty : Core.Ty 0 := .named ⟨["Base","A"], "box", 1, 1⟩ (fun _ => 2) (fun _ => .bool)
  let pack ← specialize inc dev op [2] [.bool] (.arr vec ty)
  let read ← dev.exported (path "Use" ["read"]) (.arr ty .bool)
  let xs ← dev.exported (path "Use" ["v"]) vec
  let term := Core.Term.app read.term (.app pack.term xs.term)
  let val : Bool := @Core.Term.value _ dev.world.types _ _ dev.world.runtime term Fin.elim0
  return val && !(specialize inc dev op [1] [.bool] (.arr vec ty)).isOk

private def evaluate (t : Surface.Target) (ss : Sources) : Check (List Bool) :=
  (parseSources ss).bind fun fs =>
  let env := Datatype.Source.Env.initial.external [] "vector" Source.vectorProfile
  let heads := [vectorHead, bitHead]
  let input := Vector.types Core.TypeModel.unit
  match Datatype.Adapter.prepareOver t input fs heads (vectorHead :: scalarTypes) env with
  | .error d => .error d
  | .ok P =>
    let v := P.agrees vectorHead (by simp [heads])
    let b := P.agrees bitHead (by simp [heads])
    let numeric := adapterAt t P.plan.types (Vector.types_eq _ v b)
    let combined := (P.plan.withPatterns t).combine numeric rfl
    (linkFilesWith _ _ combined.hooks fs).bind fun dev => do
      let previous := (P.plan.rules t).union (Pattern.Linker.rulesWith P.plan.patternProfile t P.plan.types) rfl
      let inc := Component.right (a := previous) (b := rules t P.plan.types) (D := P.plan.types) rfl
      let imported ← observeImport dev inc.rules
      return imported :: dev.claims.map Claim.run

#guard (evaluate .hol [ok, lib]).toOption == some [true, true, true, false, true]
#guard (evaluate .isabelle [ok, lib]).toOption == some [true, true, true, false, true]

private def rejects (more why : String) :=
  match evaluate .hol [(ok.1, ok.2 ++ more), lib] with
  | .error d => d.message.contains why
  | .ok _ => false

#guard rejects "let wrong = pass (Box v) v" "inconsistent nominal"
#guard rejects "let wrong = pass (Q.Box [|true|]) v" "inconsistent nominal"
#guard rejects "val wrong : forall ''w. box bool ''w -> bool let wrong v = true" "argument kinds"
#guard rejects "val wrong : forall ''w. marker -> bool let wrong Flag = true" "constructor pattern"

end Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Tests
