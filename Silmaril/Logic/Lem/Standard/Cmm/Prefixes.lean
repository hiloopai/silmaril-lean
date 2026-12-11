module

public import Silmaril.Logic.Lem.Standard.Cmm.Check

/-! # The predecessor set at Cmm's finite-prefixes printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration Directives.Cmm Sugar
open Library.Collections.Client

def prefixesKey : Key := ["Cmm", "finite_prefixes"]

def FinitePrefixes {α : Type} (r : α × α → Bool) (s : α → Bool) : Prop :=
  ∀ y, s y = true → Set.Finite {x | r (x,y) = true}

variable {w : World} (i : Inputs w.frame) (m : Schemas.Symbol w .member)

/-- The inner binder ranges over the entire carrier, even outside s. -/
def predecessors : Term w.frag (ctx.push elt) set :=
  letI := w.types
  let filter := edge i m (Γ := (ctx.push elt).push elt) (.var 3) (.var 0) (.var 1)
  let display := Pattern.branch i.lib.data filter
    (i.lib.setLiteral (.full i.full) [.var 0]) (i.lib.setLiteral (.full i.full) [])
  .app (i.sets.write (a := elt)) ((Domain.unbounded (.full i.full) (a := elt)).union i.lib
    (.lam (Pattern.branch i.lib.data (.bool true) display (.lam (.bool false)))))

def prefixesBody (f : Schemas.Symbol w .finite) : Term w.frag Fin.elim0 totalType :=
  .lam (.lam (.lam (.lam (every i (.var 0)
    (lem_app% (Schemas.inst f) [.var 4, predecessors i m])))))

structure Prefixes (w : World) where
  inputs : Inputs w.frame
  member : Schemas.Symbol w .member
  finite : Schemas.Symbol w .finite
  fn : Library.Lists.Inline.Check.Symbol w prefixesKey totalType
  eqn : @Term.value _ w.types _ _ w.runtime (prefixesBody inputs member finite) = fn.value

def prefixes? : Option (Prefixes w) := do
  let fn ← Library.Lists.Inline.Check.resolve w prefixesKey totalType
  let mem ← Schemas.symbol? w .member
  let f ← Schemas.symbol? w .finite
  let ⟨eqn⟩ ← checkExpanded fn (prefixesBody i mem f)
  return ⟨i, mem, f, fn, eqn⟩

end Silmaril.Logic.Lem.Standard.Cmm
