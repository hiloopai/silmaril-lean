module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedBlocking

open Silmaril.Logic.Smt
open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads

/-- Syntactic sort checking for the blocker fragment, not a checker for
arbitrary SMT terms. Equality here is integer equality. -/
def blockerSort (Γ : List (String × Ty)) : Term → Option Ty
  | .var x => Γ.lookup x
  | .bool _ => some .bool
  | .int _ => some .int
  | .app .not (.cons a .nil) =>
    if blockerSort Γ a == some .bool then some .bool else none
  | .app .and (.cons a (.cons b .nil)) =>
    if blockerSort Γ a == some .bool && blockerSort Γ b == some .bool then some .bool else none
  | .app .eq (.cons a (.cons b .nil)) | .app .lt (.cons a (.cons b .nil)) =>
    if blockerSort Γ a == some .int && blockerSort Γ b == some .int then some .bool else none
  | _ => none

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- Append one decoded blocker to the canonical initialized script, before
its `check-sat`. This checks the location and the term's syntactic sort;
it does not check the old model or run a solver. -/
def append (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) : Option Script := do
  let loc ← p.location (observations c flags)
  let s := p.scriptAt v (observations c flags) loc
  let term := clause c flags v loc (WitnessSmt.decode old hr) display
  if blockerSort s.decls term == some .bool then
    some (CatSmt.script s.decls (s.asserts ++ [term]))
  else none

/-- Observations on the full initialized carrier, independently of value
cells and the report's initial-hiding mask. -/
def fixedFootprint (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (display : Bool) : GenericExtraction.BlockingFootprint :=
  GenericExtraction.footprint p.metadata.preexec v (candidate (p.fixed v (observations c flags) loc) w) display

end Silmaril.Cerberus.Bmc.InitializedBlocking
