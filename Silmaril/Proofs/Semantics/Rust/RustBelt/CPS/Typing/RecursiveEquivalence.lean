module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Equivalence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Equivalence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
open Iris Packed OwnedDerivation

variable {GF : BundledGFunctors} [TypeG GF]

theorem equiv_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : RecursiveBody} (same : RecursiveBody.Equiv L required a b)
    {x y : PackedType GF} (self : eqtype E L x y) :
    eqtype E L (a.interp x) (b.interp y) := by
  refine RecursiveBody.Equiv.rec
    (motive_1 := fun a b _ => ∀ x y : PackedType GF, eqtype E L x y → eqtype E L (a.interp x) (b.interp y))
    (motive_2 := fun a b _ => ∀ x y : PackedType GF, eqtype E L x y →
      List.Forall₂ (eqtype E L) (interpList x a) (interpList y b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ same x y self
  · exact fun _ _ self => self
  · exact fun _ _ _ => ⟨subtype_refl E L _, subtype_refl E L _⟩
  · exact fun _ _ _ => ⟨subtype_refl E L _, subtype_refl E L _⟩
  · exact fun _ _ _ => ⟨subtype_refl E L _, subtype_refl E L _⟩
  · intro n a b _ ih x y self
    exact ⟨Shared.OwnedPointer.own_mono E L n _ _ (ih x y self).1,
      Shared.OwnedPointer.own_mono E L n _ _ (ih x y self).2⟩
  · intro _ _ _ _ forward backward _ ih x y self
    exact shr_proper E L _ _ _ _
      ⟨lifetime_inclusion_interp E available forward, lifetime_inclusion_interp E available backward⟩
      (ih x y self)
  · intro _ _ _ _ forward backward _ ih x y self
    exact Shared.UniqueRef.uniq_proper E L _ _ _ _
      ⟨lifetime_inclusion_interp E available forward, lifetime_inclusion_interp E available backward⟩
      (ih x y self)
  · intro _ _ _ ih x y self
    exact product_proper' E L _ _ (ih x y self)
  · intro _ _ _ ih x y self
    exact sum_proper' E L _ _ (ih x y self)
  · intro a b _ ih x y self
    have unit := prod2_unit_leftid E L (packedProduct2 (a.interp x) packedUnit)
    have tail := prod2_unit_rightid E L (a.interp x)
    have body := ih x y self
    exact ⟨subtype_trans E L _ _ _ unit.1 (subtype_trans E L _ _ _ tail.1 body.1),
      subtype_trans E L _ _ _ (subtype_trans E L _ _ _ body.2 tail.2) unit.2⟩
  · intro _ _ _ ih x y self
    exact ⟨(ih y x ⟨self.2, self.1⟩).2, (ih y x ⟨self.2, self.1⟩).1⟩
  · exact fun _ _ _ => .nil
  · intro _ _ _ _ _ _ head tail x y self
    exact .cons (head x y self) (tail x y self)

theorem fixed_equiv (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : RecursiveBody} (guardA : a.Guarded) (guardB : b.Guarded)
    (same : RecursiveBody.Equiv L required a b) :
    eqtype E L (a.fixed (GF := GF) guardA) (b.fixed guardB) :=
  fixpoint_proper E L _ _ (interp_contractive guardA) (interp_contractive guardB)
    (fun _ _ self => equiv_interp E L available same self)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
