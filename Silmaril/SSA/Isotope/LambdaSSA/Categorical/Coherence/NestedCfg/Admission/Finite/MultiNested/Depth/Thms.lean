module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Admission.Finite.MultiNested.Depth.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Live.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepthSyntax
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepth

/-! # Exact witness agreement for bounded nested admission -/

public section

universe v u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested.Depth

open CategoryTheory CategoryTheory.Limits
open Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

variable {Φ : Type v} [HasTy Φ (Ty Empty)]

/-- Recover the masks, checked original routes and bounded anchors at
each level of a successful syntax check. -/
theorem check?_sound {d : Nat} (shape : Shape d) {Γ : VCtx (Ty Empty)} {out : RouteLayout Empty}
    {raw common : Region Φ} (ok : check? shape Γ out raw = some common) : TableCheck Γ out raw common :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepthSyntax.checked shape ok

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C] [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty Empty) V) [InstructionModel J M Φ]

/-- Compare any two exact denotations of the original written table. The
recursive proof restricts and compares the native iterations at each
level, preserving the ambient captures and ordered outward exits. -/
theorem compare?_sound {d : Nat} (shape : Shape d) {Γ : VCtx (Ty Empty)} {L : LCtx (Ty Empty)} {raw : Region Φ}
    (roll : IterationRolling C) (ok : compare? shape raw Γ L = .certified)
    {h h' : raw.HasType Γ L} {f g : J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M L)}
    (left : RegionDenotes J M h f) (right : RegionDenotes J M h' g) : f = g :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepth.compare J M shape roll ok left right

end Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested.Depth
