module

public import Silmaril.Logic.Lem.Directives.Linker.External.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Interpreting a selected backend format at a typed use -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.External
open Core Elaboration

/-- An external implementation must give the *whole* format an
extensional interpretation on the ordered holes, on the indicated
carriers. No name or text is interpreted by default. -/
abbrev Formats (D : TypeModel) :=
  letI := D
  (target : Surface.Target) → (owner subject : Key) → (text : String) →
  {n k : Nat} → (inputs : Ctx n k) → (result : Ty n) → (δ : TyEnv n) →
    Option (Env δ inputs → Val δ result)

namespace Inputs

variable {w : Frame} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}
  {a : Special t s d} (p : Inputs w a)

abbrev Recipe := Term w.frag p.types p.result

def lookup (f : Formats w.types) (δ : TyEnv p.params.length) :=
  f t s.path a.key a.format p.types p.result δ

/-- A separate obligation on the external printer, for the particular
type instance. The operation on arbitrary hole values must match the
recipe. In particular, an absent operation does not agree. -/
def Interprets (f : Formats w.types) (δ : TyEnv p.params.length) (body : p.Recipe) : Prop :=
  letI := w.types
  p.lookup f δ = some (fun ρ => body.eval w.runtime δ ρ)

/-- Substitute actual arguments under the binders of each checked hole.
Globals stay in the declaring frame. A residual result can be a function. -/
def use {m} {Γ : Ctx p.params.length m} (f : Formats w.types)
    (args : Inline.Sub w.frag p.domains Γ) (δ : TyEnv p.params.length)
    (ρ : @Env _ _ w.types δ Γ) :=
  letI := w.types
  (p.lookup f δ).map fun op => op (fun i => (Inline.subst args (p.args i)).eval w.runtime δ ρ)

end Inputs

namespace Printer

variable {w : Frame} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}
  {a : Special t s d} (p : Printer w a)

def source (δ : TyEnv p.params.length) :=
  letI := w.types
  Curried.uncurry δ p.domains p.result (w.runtime _ p.symbol δ)

/-- Factoring a source definition through the holes does not depend
on a backend interpretation. -/
def Factors (body : p.Recipe) : Prop :=
  letI := w.types
  ∀ δ ρ, (Inline.subst p.args body).eval w.runtime δ ρ = p.source δ ρ

def applyBody (b : Body w.frag ⟨p.params.length, Ty.arrows p.domains p.result⟩) :
    Term w.frag p.domains p.result :=
  Term.apps (Inline.subst (fun i => i.elim0) b) Term.var

end Printer
end Silmaril.Logic.Lem.Directives.Linker.External
