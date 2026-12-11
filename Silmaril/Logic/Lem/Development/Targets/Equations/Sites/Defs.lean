module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs
public import Silmaril.Logic.Lem.Recursion.Lowering.Defs

/-! # Compiling the recursive clauses of a linked group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Development.Target.Compilation
open Core

variable {n k : Nat} {S : Recursion.Signature n k} {F G : Fragment}

/-- Route the auxiliary tests and patterns to the incoming data and list operations. -/
def basis (w : Elaboration.World) : Hom Recursion.builtins w.frag :=
  fun s => Sum.elim (w.data s) (w.lists s)

/-- Use the group's actual symbols. The generated builtin copy can be
identified with the original imports when they have standard meanings. -/
def clauseMap (post : Hom (F.sum S.fragment) G)
    (lib : Hom Recursion.builtins G) : Hom (Recursion.target F S) G :=
  fun s => Sum.elim (post s) (lib s)

/-- Emit the ordered clause list of each group member into the final
fragment. These are separate obligations for an installed group. -/
def clausesInto {α : Type}
    (emit : ∀ {l} {Γ : Ctx n l} {a}, Term G Γ a → Term G Γ a → α)
    (g : Recursion.Group F S) (post : Hom (F.sum S.fragment) G)
    (lib : Hom Recursion.builtins G) : List (Fin k × α) :=
  let f := clauseMap post lib
  (List.finRange k).flatMap fun i => (g.rules i).clauses.map fun row =>
    (i, emit ((row.lhs i).map f) (row.body.lower.map f))

end Silmaril.Logic.Lem.Development.Target.Compilation
