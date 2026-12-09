module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

variable {GF : BundledGFunctors} [TypeG GF]

/-! A proof-track package for the combined source shape. The source field is
the inductive `Body` derivation for the represented boxed-call cleanup
fragment, whose syntax is
F-let, boxed F-call, lifetime end, result delete and frame delete. The
remaining fields are the independently indexed #7416 layout extraction,
result transfer and exact delete-width obligation. The semantic post-delete
theorem is derived from these fields. The final open-layout-to-`Body`
correspondence remains an explicit follow-up because the two syntax indices
have different scopes. -/
/-! A smallest common source fragment with no lifetime-bearing argument. It
retains the boxed call, the actual result slot, and the post-return deletes,
so its source and cleanup indices can be checked directly. -/
def boxedCallDeleteBody : Expr :=
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "arg")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "moveBox") (.recursive .anon [.named "calleeReturn", .named "input"] moveBoxFunctionBody) <|
  Typing.letCall (.var "moveBox") [.var "arg"] (.named "result") <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

structure CombinedCallDelete where

  source : MainDerivation "return" boxedCallDeleteBody
  extraction : LayoutExtract external locals (site.inputs signature) input frame
  transfer : OpenSort.LayoutIncl (external.replace Substitution.weakenVal)
    (locals.replace Substitution.weakenVal)
    (site.result signature :: frame.subst Substitution.weakenVal) contract.demand
  deleteWidths : ∀ env : Env GF ReturnScope,
    DeleteWidths env (.sizeOf returnType) (.sizeOf returnType) (.typed returnType)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
