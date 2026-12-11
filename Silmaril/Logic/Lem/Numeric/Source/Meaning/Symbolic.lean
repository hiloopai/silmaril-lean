module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Scope
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Instances

/-! # A common expression tree at each admitted size assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (TypeModel TyEnv Model)
open Elaboration (Frame Namespace)

variable {s : Signature} {T : TypeModel} {F : Core.Fragment}
  {ν : Assignment s.params.sizes.length} {ns : Namespace}

/-- The last summand is open to the surrounding language, including
family and class references. Every child can use any summand. -/
def profile (ns : Namespace) (s : Signature) (ν : Assignment s.params.sizes.length)
    (X : Forms s.params.types) : Forms s.params.types :=
  Forms.sum (Vectors s.params.sizes ν s.params.types) (Forms.sum (Scoped ns s ν) X)

abbrev Meanings (T : TypeModel) {ps} (X : Forms ps) :=
  letI := T; (δ : TyEnv ps.length) → Handler X (Site.Value δ)

noncomputable def direct (ok : Satisfies s.scheme.ranges ν) {X : Forms s.params.types}
    (μ : Meanings (Vector.types T) X) : Meanings (Vector.types T) (profile ns s ν X) :=
  letI := Vector.types T
  fun δ => Handler.sum (Vectors.value T δ) (Handler.sum (Scoped.value ν ok δ) (μ δ))

/-- One source tree works for every ordinary type and value environment.
The symbolic type and each binder use the same admitted assignment. -/
def Reads (get : Lookup F) (ns : Namespace) (M : @Model (Vector.types T) F)
    (ok : Satisfies s.scheme.ranges ν) {X : Forms s.params.types}
    (μ : Meanings (Vector.types T) X) (ls : Locals s) (e : Surface.ExprNode)
    {a : s.params.Ty} (u : Expr F s.scheme.ranges (ctx ls) a) : Prop :=
  letI := Vector.types T
  ∃ t : Tree get ns s.params.types (profile ns s ν X) (names ls) (context ν ls) e (a.erase ν),
    ∀ δ ρ, t.denote M δ (direct ok μ δ) (env ν δ ls ρ) = u.eval M ν ok δ ρ

end Silmaril.Logic.Lem.Numeric.Source.Meaning
