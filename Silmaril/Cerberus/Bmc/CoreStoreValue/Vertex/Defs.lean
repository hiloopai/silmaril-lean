module

public import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs
public import Silmaril.Cerberus.Bmc.LoadedValues.Defs

/-! Evaluate the Core store operand at a generated Preexec vertex. The vertex's
Core action is the occurrence at the same position of the checked metadata table;
the integer environment at that occurrence is supplied. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex

open Core Core.Dynamics CoreAdapter PreexecCat

variable {a σ : Type}

abbrev Body (a : Type) := Expr Codec.wireModel a BaseType Sym

/-- The Core occurrence at a vertex's position in occurrence order. For a
successful `CoreActionMetadata.generate`, `occurrence_row` ties it to that vertex's row. -/
def occurrence (e : Body a) (g : CoreActionMetadata.Generated σ) (v : Vertex g.preexec) :
    Option (Path × StoreSyntax a) :=
  (CoreActionMetadata.occurrences [] e)[v.val]?

/-- The specified integer operand of the store at `v`, evaluated in the supplied
environment for that occurrence's path. `none` for non-stores, unsupported shapes,
and operands that do not evaluate to a specified integer. -/
def value (file : Program) (envAt : Path → Env) (e : Body a) (g : CoreActionMetadata.Generated σ)
    (v : Vertex g.preexec) : Option Int :=
  (occurrence e g v).bind fun o => evaluate file (envAt o.1) o.2

/-- The `LoadedValues` write payload of that evaluated store. -/
def write {τ : Type} (file : Program) (envAt : Path → Env) (e : Body a) (g : CoreActionMetadata.Generated σ)
    (v : Vertex g.preexec) : Option (LoadedValues.Write τ) :=
  (value file envAt e g v).map fun n => .scalar (.specified n)

end Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex
