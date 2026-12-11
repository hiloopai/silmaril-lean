module

public import Silmaril.Logic.Lem.Directives.Family.Equations.Defs
public import Silmaril.Logic.Lem.Directives.Family.Semantics
public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs

import Silmaril.Proofs.Logic.Lem.Directives.Family.Equations.Evaluation

/-! # Which laws do the compiled constructor equations enforce? -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Checked
open Core Indreln.Binders
open Reconstruction.Expression (Lookup)
open Development.Target (EquationCompiler)
open Silmaril.Inst (Comorphism)

variable {n : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) (r : Ty n)

/-- At a single permitted assignment, quantify over all values of the fields, callbacks and default. -/
theorem hit_iff {D : TypeModel} (M : Model G) (δ : TyEnv n) :
    let l := q.atTypes σ
    (∀ i ρ, (l.hitLeft r i ((q.ctor σ i).map f) ((q.elim σ has r).map f)).eval M δ ρ =
      (l.hitRight r i).eval M δ ρ) ↔
    l.OnConstructors δ (q.make σ (M.reduct f) δ) ((q.elim σ has r).value (M.reduct f) δ) :=
  Proofs.hit_iff q σ has f r M δ

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

/-- The emitted open equations quantify over every assignment. They impose no default on misses. -/
theorem hits_iff (E : EquationCompiler c) (X : B.Mod (c.sig G)) :
    let A := (c.mod G X).reduct f
    letI := A.types
    (∀ row ∈ q.hits σ has f r E.emit, (B.I.obj (c.sig G)).Sat X row.2) ↔
      ∀ δ, (q.atTypes σ).OnConstructors δ (q.make σ A.terms δ) ((q.elim σ has r).value A.terms δ) :=
  Proofs.hits_iff q σ has f r E X

/-- Once the Boolean rows hold in the same model, realization at another result type requires
its own rows, coverage when promised and the default equation on misses. No separate
constructor injectivity or disjointness assumption is needed. -/
theorem realizes_iff (E : EquationCompiler c) (X : B.Mod (c.sig G))
    (tests : ∀ row ∈ q.hits σ has f .bool E.emit, (B.I.obj (c.sig G)).Sat X row.2) :
    let A := (c.mod G X).reduct f
    letI := A.types
    (∀ δ, q.Realizes σ A.terms δ r) ↔
      (∀ row ∈ q.hits σ has f r E.emit, (B.I.obj (c.sig G)).Sat X row.2) ∧
      (q.exhaustive = true → ∀ δ, Function.Surjective (q.make σ A.terms δ)) ∧
      ∀ δ, (q.atTypes σ).OnMiss δ (q.make σ A.terms δ) ((q.elim σ has r).value A.terms δ) :=
  Proofs.realizes_iff q σ has f r E X tests

end Silmaril.Logic.Lem.Directives.Family.Checked
