module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Check
public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed

import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Vectors

/-! # Compositional lowering and recovery of original vector operations -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (TyEnv TypeModel Fragment)
open Elaboration (World Namespace Rules)

variable {ps names : List String} {ν : Assignment names.length}
  {F : Fragment} {T : TypeModel} {M : @Core.Model (Vector.types T) F}

/-- Arbitrary children can use other profiles, including in a symbolic scope. -/
theorem Vectors.realizes (v : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (δ : TyEnv ps.length) (ok : Condition (Vectors names ν ps) F) :
    letI := Vector.types T
    Realizes M δ (Vectors.code v.hom) ok (Vectors.value T δ) :=
  Proofs.realizes v δ ok

variable {w : World} {ns : Namespace} {r : Rules}

/-- The ordinary checker licenses closed positions in every enclosing policy admitting the numeric steps. -/
theorem Vectors.licensed (o : Adapter.Operations T w r) (ok : Condition (Closed ps) w.frag) :
    letI := Vector.types T
    Licensed w ns (Vectors.code o.vec.hom) ok :=
  Proofs.licensed o ok

variable {ls : List String} {Γ : Core.Ctx ps.length ls.length} {a : Core.Ty ps.length}
  {e : Surface.ExprNode} {t : Core.Term F Γ a} {cs : List (Elaboration.Premise F ps)}

/-- Recover typing and positional meaning from the actual checked step in its original frame. -/
theorem Vectors.observed (h : Adapter.Step M ps ls Γ e t cs) :
    letI := Vector.types T
    ∃ v : Closed ps ⟨ls, Γ, e, a⟩ (fun i => site (cs.get i)), ∀ δ,
      t.eval M δ = Vectors.value T δ v (fun i => (cs.get i).term.eval M δ) :=
  Proofs.observed h

/-- The child equalities are precisely `Installed.matches`. The parent need not be the canonical emitter. -/
theorem Vectors.installed {G} (N : @Core.Model (Vector.types T) G) (f : Core.Hom F G)
    (h : letI := Vector.types T; Adapter.Step (N.reduct f) ps ls Γ e t cs) :
    letI := Vector.types T
    ∃ v : Closed ps ⟨ls, Γ, e, a⟩ (fun i => site (cs.get i)), ∀ δ
      (children : ∀ i, (site (cs.get i)).Code G),
      (∀ i, children i = (cs.get i).term.map f) →
      (t.map f).eval N δ = Vectors.value T δ v (fun i => (children i).eval N δ) :=
  Proofs.installed N f h

end Silmaril.Logic.Lem.Numeric.Source.Meaning
