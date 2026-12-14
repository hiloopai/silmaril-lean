module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Kleisli

/-! # Using a larger computation carrier in the small Kleisli model -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.SmallModel
open Elgot

universe v
variable (m : Type → Type v) [∀ X, Small.{0} (m X)]

/-- Only the computation representation changes. In particular, a
weak tree over Forth events has such a representation. -/
def Carrier (X : Type) : Type := Shrink.{0} (m X)

variable {m} {X Y : Type}

noncomputable def decode : Carrier m X ≃ m X := (equivShrink (m X)).symm

variable [Monad m]

noncomputable instance carrierMonad : Monad (Carrier m) where
  pure x := decode.symm (pure x)
  bind x f := decode.symm (decode x >>= fun a => decode (f a))

@[simp] theorem decode_pure (x : X) : decode (pure x : Carrier m X) = pure x :=
  decode.apply_symm_apply _

@[simp] theorem decode_bind (x : Carrier m X) (f : X → Carrier m Y) :
    decode (x >>= f) = decode x >>= fun a => decode (f a) :=
  decode.apply_symm_apply _

instance carrierLawful [LawfulMonad m] : LawfulMonad (Carrier m) :=
  LawfulMonad.mk' _ (fun x => decode.injective (by change decode (x >>= pure) = decode x; simp))
    (fun _ _ => decode.injective (by simp))
    (fun _ _ _ => decode.injective (by simp [bind_assoc]))

variable [Iterate m]

noncomputable instance carrierIterate : Iterate (Carrier m) where
  iter f x := decode.symm (iter (fun a => decode (f a)) x)

noncomputable def embedding : Embedding (Carrier m) m where
  map := decode
  injective := fun h => decode.injective h
  map_pure := decode_pure
  map_bind := decode_bind
  map_iter _ _ := decode.apply_symm_apply _

instance carrierElgot [LawfulMonad m] [LawfulElgotMonad m] : LawfulElgotMonad (Carrier m) :=
  embedding.lawful

variable {A P W : Type}

noncomputable def encodeHandler (raw : Effects.HandlerM m A P W) :
    Effects.HandlerM (Carrier m) A P W :=
  fun p st => decode.symm (raw p st)

end Silmaril.Calculi.Forth.Premonoidal.Recursive.SmallModel
