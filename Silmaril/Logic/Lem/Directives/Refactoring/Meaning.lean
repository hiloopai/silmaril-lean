module

public import Silmaril.Logic.Lem.Directives.Refactoring.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Refactoring.Meaning

/-! # Meaning of independently checked refactorings -/

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring
open Core Elaboration Lem.Development

variable {w u v : World} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
  {e : Extension w u} {f : Extension w v} {x : Term u.frag Γ a} {y : Term v.frag Γ a}

/-- Agreement on the inputs suffices in any two interpretations that obey
their own definition equations and installation contracts. -/
theorem Compared.eval (h : Compared e f x y) {P Q : InstallPolicy} {C B : Contract w.frag}
    {D : TypeModel} {M : Model u.frag} {N : Model v.frag}
    (left : Interpretation.mk D M ∈ (follow P e C).admitted)
    (right : Interpretation.mk D N ∈ (follow Q f B).admitted)
    (base : M.reduct e.hom = N.reduct f.hom) (δ : TyEnv n) (ρ : Env δ Γ) :
    x.eval M δ ρ = y.eval N δ ρ :=
  Proofs.eval h left right base δ ρ

/-- Both designated interpretations are admitted and have the original
runtime as reduct, even if the two developments allocate different keys. -/
theorem Compared.run (h : Compared e f x y) (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    x.eval (u.runtimeAt e.types_eq) δ ρ = y.eval (v.runtimeAt f.types_eq) δ ρ :=
  Proofs.run h δ ρ

/-- Equality of complete polymorphic value functions. -/
theorem Compared.symbols {s : Scheme} {c : u.frag.Const s} {c' : v.frag.Const s}
    (h : Compared (Γ := Fin.elim0) e f (Indreln.Binders.global (n := s.arity) c) (Indreln.Binders.global c')) :
    u.runtimeAt e.types_eq s c = v.runtimeAt f.types_eq s c' :=
  Proofs.symbols h

/-- Includes false assertions. Equality alone cannot discharge a claim. -/
theorem Compared.claims {l : Claim u} {r : Claim v} (h : Compared e f l.term r.term) :
    l.run = r.run :=
  Proofs.claims h

theorem Corresponds.holds {p : Sentence u.frag} {q : Sentence v.frag} (h : Corresponds e f p q) :
    p.holds (runtime u) ↔ q.holds (runtime v) :=
  Proofs.holds h

end Silmaril.Logic.Lem.Directives.Refactoring
