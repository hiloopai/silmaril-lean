module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
open Iris Packed OwnedDerivation

variable {GF : BundledGFunctors} [TypeG GF]

theorem subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {p : Polarity} {a b : RecursiveBody}
    (sub : RecursiveBody.Subtype L required p a b) {x y : PackedType GF} (self : subtype E L x y) :
    subtype E L (a.interp (p.left x y)) (b.interp (p.right x y)) := by
  refine RecursiveBody.Subtype.rec
    (motive_1 := fun p a b _ => subtype E L (a.interp (p.left x y)) (b.interp (p.right x y)))
    (motive_2 := fun p a b _ => List.Forall₂ (subtype E L) (interpList (p.left x y) a) (interpList (p.right x y) b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sub
  · exact self
  · intro p
    exact subtype_refl E L _
  · intro p
    exact subtype_refl E L _
  · intro p
    exact subtype_refl E L _
  · intro _ _ _ n _ pointee
    exact Shared.OwnedPointer.own_mono E L n _ _ pointee
  · intro _ _ _ _ _ edge _ pointee
    exact Packed.shr_mono E L _ _ _ _ (lifetime_inclusion_interp E available edge) pointee
  · intro p _ _ _ _ edge _ _ forward backward
    cases p <;> exact Shared.UniqueRef.uniq_mono E L _ _ _ _
      (lifetime_inclusion_interp E available edge) ⟨forward, backward⟩
  · intro _ _ _ _ fields
    exact product_mono' E L _ _ fields
  · intro _ _ _ _ variants
    exact sum_mono' E L _ _ variants
  · intro p
    exact .nil
  · intro _ _ _ _ _ _ _ head tail
    exact .cons head tail

theorem fixed_subtype (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : RecursiveBody} (guardA : a.Guarded) (guardB : b.Guarded)
    (sub : RecursiveBody.Subtype L required .positive a b) :
    subtype E L (a.fixed (GF := GF) guardA) (b.fixed guardB) :=
  fixpoint_mono E L _ _ (interp_contractive guardA) (interp_contractive guardB)
    (fun _ _ self => subtype_interp E L available sub self)

theorem subtype_width {L : LocalCtx} {E : ExternalCtx} {p : Polarity} {a b : RecursiveBody}
    (sub : RecursiveBody.Subtype L E p a b) (w : Nat) : a.width w = b.width w := by
  refine RecursiveBody.Subtype.rec
    (motive_1 := fun _ a b _ => a.width w = b.width w)
    (motive_2 := fun _ a b _ => widths w a = widths w b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sub
  · rfl
  · intro p; rfl
  · intro p; rfl
  · intro p; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro _ _ _ _ fields
    simp only [width, fields]
  · intro _ _ _ _ variants
    simp only [width, variants]
  · intro p; rfl
  · intro _ _ _ _ _ _ _ head tail
    simp only [widths, head, tail]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
