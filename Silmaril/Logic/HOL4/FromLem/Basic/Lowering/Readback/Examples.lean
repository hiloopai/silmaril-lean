module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Source
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Rejections with the predicate model still abstract -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open scoped Lem.Shallow
variable (q : (D : Core.TypeModel) → Lem.Standard.Predicates D) {O : TypeOps} (L : Library O)

attribute [local irreducible] batch

/-- Change the value inside the lambda but preserve the expected claim header. -/
private def wrong := (fields true true).take 4 ++ (fields true false).drop 4

example : ((Lem.Standard.VerifiedTargets.Emitted.Subject.claim (claim q true true)).decode
    (imports Client.plan L (Source.functionDecl L).target ((build q).files.extension.trackKeys fun _ _ => none)
      (refs q)) wrong).isSome := by lem_rfl

example : (inspect q L true true wrong).isNone := by lem_rfl

example : (inspect q L true true ((fields true true).map fun s =>
    if s == "min" then "observe" else s)).isNone := by lem_rfl

example : (inspect q L true true ((fields true true).map fun s =>
    if s == "0" then "1" else s)).isNone := by lem_rfl

example : (readClaim Client.plan L (Source.functionDecl L).target (claim q true true)
    (refs q ++ refs q) (fields true true)).isNone := by lem_rfl

/-- The combined linker has expanded the comparator to anonymous primitives. -/
example : (checkClaim Client.plan L (Source.functionDecl L).target (build q)
    (claim q true true).claim).isNone := by lem_rfl

example : (checkExpanded (build q) Client.plan L (Source.functionDecl L).target
    (Client.expression (F := (build q).world.frag) (same q).symbol (structural q).symbol
      ((build q).world.data _ .pair) true) (claim q true true).claim.term).isSome := by lem_rfl

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
