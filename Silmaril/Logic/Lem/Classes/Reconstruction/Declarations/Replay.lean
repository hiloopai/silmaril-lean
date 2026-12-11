module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Model

/-! # Kernel reduction of class methods with overloaded numerals

Both the original term and the proposal refer to a scalar symbol. A
transport of the entire embedding across an extensional carrier equality
can block reduction of the symbol comparator. The Map reader already
attaches this equality to each symbol. Use that presentation on both
sides, proving equality of the full results, including failures.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Replay
open Core
open Elaboration (Component Rules World Hooks Extension includeThrough)
open Library.Collections.Client.Schemas.Maps (scalarImports)

variable {t : Surface.Target} {r : Rules} {w : World} {D base : TypeModel}
  (i : Component (Library.Adapter.rules t base) r D) (hr : w.rules = some r)
  (hd : w.types = D) (e : D = Library.Scalar.types base)

abbrev imports : Library.Adapter.Imports base w (hd.trans e) :=
  includeThrough
    ((e ▸ i : Component (Library.Adapter.rules t base) r (Library.Scalar.types base)).includes hr (hd.trans e))
    (Library.Adapter.ownBasis t base)

theorem imports_eq : imports i hr hd e = scalarImports i e hr hd := by cases e; rfl

variable {n d : Nat} {Γ : Ctx n d}

/-- Keep the actual conversion, instance search and diagnostic. Only
the proof in the successful subtype needs to be transported back. -/
def convert (ctx : Adapter.Context) (ns : Elaboration.Namespace)
    (b : Bindings Γ) (span : Surface.Span) (fuel k : Nat) (a : Ty n) :
    Elaboration.Check {u : Term w.frag Γ a // Adapter.Converted ctx ns (imports i hr hd e) b k u} :=
  (Adapter.convert ctx ns (scalarImports i e hr hd) b span fuel k a).map fun u =>
    ⟨u.val, (imports_eq i hr hd e).symm ▸ u.property⟩

theorem convert_eq (ctx : Adapter.Context) (ns : Elaboration.Namespace)
    (b : Bindings Γ) (span : Surface.Span) (fuel k : Nat) (a : Ty n) :
    Adapter.convert ctx ns (imports i hr hd e) b span fuel k a = convert i hr hd e ctx ns b span fuel k a := by
  cases e; unfold convert
  change Adapter.convert ctx ns (scalarImports i rfl hr hd) b span fuel k a = _
  cases Adapter.convert ctx ns (scalarImports i rfl hr hd) b span fuel k a <;> rfl

-- Build each subtype by rewriting its right-hand side. This retains
-- the original branches of the hook and the order of the dispatchers.
def expression (cls : Component (Adapter.rules t) r D) (fuel : Nat) :
    {h : Elaboration.ExpressionHook w // h = (Adapter.numerals cls i e fuel).expression w hr hd} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; simp only [Adapter.numerals, convert_eq i hr hd e]

def numerals (cls : Component (Adapter.rules t) r D) (fuel : Nat) : Hooks (some r) D :=
  { Adapter.numerals cls i e fuel with expression := fun _ hr hd => (expression i hr hd e cls fuel).val }

theorem numerals_eq (cls : Component (Adapter.rules t) r D) (fuel : Nat) :
    Adapter.numerals cls i e fuel = numerals i e cls fuel :=
  congrArg (fun x => {Adapter.numerals cls i e fuel with expression := x})
    (funext fun _ => funext fun h => funext fun g => (expression i h g e cls fuel).property.symm)

def hooks (p : Standard.Prepared t) (inc : Component p.rules r p.types) :
    {h : Hooks (some r) p.types // h = p.adapter r inc} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; simp only [Standard.Prepared.adapter, Standard.Prepared.adapterWith,
    Standard.Prepared.expressionHooks, numerals_eq]

/-- For reduction under a supplement, pass this adapter to the same
composition and rewrite with `adapter_eq` to recover the actual link. -/
def adapter (p : Standard.Prepared t) : Elaboration.Adapter p.rules p.types :=
  fun _ inc => (hooks p inc).val

theorem adapter_eq (p : Standard.Prepared t) : adapter p = p.adapter :=
  funext fun _ => funext fun inc => (hooks p inc).property

/-- Applies to any active hooks and any actual extension. Equality
includes the selected language, all the method trees and their slots. -/
def read (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    (hr : w.rules = some r) (hd : w.types = p.types) {v} (f : Extension w v)
    (s : Elaboration.Scope) (d : Surface.Decl) (pub : Elaboration.Publication)
    (fuel : Nat) (h : Hooks (some r) p.types) :
    {x : Option (Evidence (p.classes.trans inc) hr f s d pub) // x = standardWith? p inc hr hd f s d pub fuel h} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; simp only [standardWith?, scalarLanguageWith, Language.imported,
    imports_eq ((p.scalarPart p.expressionPart).trans inc) hr hd p.scalars.eq_types.symm]

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Replay
