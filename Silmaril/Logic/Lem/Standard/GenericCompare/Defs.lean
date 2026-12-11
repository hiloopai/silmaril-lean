module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs

/-! # The inferred comparator in a linked Basic_classes file -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.GenericCompare

open Core Elaboration
open Datatype.Adapter (anchor)
open VerifiedTargets.Emitted.Order (Inputs ord)
open ToIsabelle.Basic.Order (schema)

def key : Key := ["Basic_classes", "genericCompare"]

abbrev constructor := (schema []).header.self anchor (0 : Fin 1)
-- Use the linker's canonical empty argument vector for a nullary nominal.
abbrev result : Ty 1 := constructor.subst (fun _ => .bool)
abbrev arg : Ty 1 := .param 0
abbrev predicate := Library.Basic.cmpTy arg
abbrev scheme : Scheme := ⟨1, predicate.arr (predicate.arr (arg.arr (arg.arr result)))⟩

/-- The two comparisons can disagree. Less takes priority even when both hold. -/
def choose (less equal : Bool) : Ordering :=
  if less then .lt else if equal then .eq else .gt

variable {w : World}

/-- The constructor at its canonical key, in the same model as the shallow export. -/
def returned {D : TypeModel} (L : Inputs w) (same : w.types = D) (o : Ordering) : @Val _ D Fin.elim0 ord :=
  w.runtimeAt same _ (L.ctor o).val (fun _ => ⟨Bool, false⟩)

def alternative {d} {Γ : Ctx 1 d} (L : Inputs w) (o : Ordering) : Term w.frag Γ result :=
  .global ⟨_, (L.ctor o).val, fun _ => .bool⟩

/-- Template for comparison with the original saved body. -/
def body (lib : @Sugar.Library w.types _ w.runtime) (L : Inputs w) : Body w.frag scheme :=
  letI := w.types
  .lam (.lam (.lam (.lam
    (Pattern.branch lib.data (lem_app% (Term.var 3) [.var 1, .var 0]) (alternative L .lt)
      (Pattern.branch lib.data (lem_app% (Term.var 2) [.var 1, .var 0]) (alternative L .eq) (alternative L .gt))))))

/-- A public spelling, the actual constructor exports and the branch
condition for every pointed carrier and every pair of predicates. -/
structure Certified {t ss} (d : Linked t ss) (path : Key) where
  value : Shallow.Value d.development path scheme
  canonical : value.key = key
  ordering : Inputs d.development.world
  branch : ∀ δ less equal x y o,
    value.apply δ less equal x y = returned ordering d.development.files.extension.types_eq o ↔
      choose (less x y) (equal x y) = o

end Silmaril.Logic.Lem.Standard.GenericCompare
