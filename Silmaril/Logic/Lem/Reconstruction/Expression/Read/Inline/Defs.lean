module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Use
public import Silmaril.Logic.Lem.Development.Definitions.Thms

/-! # Original references and applications with selected inline bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline
open Core Elaboration Directives

variable (w : World) (target : Surface.Target) (ns : Namespace) (ps : List String)

/-- Keep the canonical key, exact selected expansion, complete type
substitution, and original lexical resolution. -/
inductive Form : Forms ps where
  | ref {ls Γ p k} (b : SavedBody w.runtime w.lookup k) (args : Fin b.scheme.arity → Ty ps.length)
      (localFree : ls.finIdxOf? p.root.val = none) (found : ns.Resolves (components p) k)
      (marked : Linker.marked target ns p k) (selected : w.inlineAt k = some b) :
      Form ⟨ls, Γ, .ident p, b.scheme.body.subst args⟩ Fin.elim0
  | app {ls Γ f x a b} (marked : Linker.inlineHead target ns ls f.val) :
      Form ⟨ls, Γ, .app f x, b⟩ (Fin.cons ⟨ls, Γ, f.val, .arr a b⟩ (fun _ : Fin 1 => ⟨ls, Γ, x.val, a⟩))

variable {w target ns ps}

def code : Handler (Form w target ns ps) (Site.Code w.frag)
  | _, _, _, .ref b args .., _ => Linker.insertBody ⟨b.scheme, b.sym, args⟩ b.term
  | _, _, _, .app _, children => Directives.Inline.apply (children 0) (children 1)

def ready : Condition (Form w target ns ps) w.frag := fun _ _ => True

/-- Direct source semantics in an arbitrary model. A name uses the
original symbol. Application uses the functions supplied by the children. -/
def meaning {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Handler (Form w target ns ps) (Site.Value δ)
  | _, _, _, .ref b args .., _, _ => Ref.eval M δ ⟨b.scheme, b.sym, args⟩
  | _, _, _, .app _, children, ρ => children 0 ρ (children 1 ρ)

/-- Only the preferred expansion at a marked, resolved spelling requires
a scheme equation. Beta contraction adds no model assumptions. -/
def equations (w : World) (target : Surface.Target) (ns : Namespace) :
    Set (ToHOL.family.Assertion w.frag) :=
  {e | ∃ p k, ns.Resolves (components p) k ∧ Linker.marked target ns p k ∧
    ∃ b : SavedBody w.runtime w.lookup k, w.inlineAt k = some b ∧
      e = ToHOL.equation (Indreln.Binders.global b.sym) b.term}

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline
