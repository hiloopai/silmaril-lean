module

public import Silmaril.Logic.Lem.Library.Structural.Tuple
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Product

/-! # Interpretation of the parsed tuple operations on Isabelle/HOL's product subset -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Tuple
open Isabelle.HOL.Native HOLLight
open ToIsabelle.Basic (pairEmbedding)

universe u
variable {A B : HOL.Pointed} {X Y : Carrier.{u}}
  (e : A.carrier ↪ X.val) (f : B.carrier ↪ Y.val) (p : A.carrier × B.carrier)

theorem fst_rep : Product.fst X Y (pairEmbedding e f p) = e (fst A B p) := by
  rw [fst_eq]; exact Product.fst_rep X Y _ _

theorem snd_rep : Product.snd X Y (pairEmbedding e f p) = f (snd A B p) := by
  rw [snd_eq]; exact Product.snd_rep X Y _ _

theorem swap_rep :
    Product.rep Y X (Product.snd X Y (pairEmbedding e f p)) (Product.fst X Y (pairEmbedding e f p)) =
      pairEmbedding f e (swap A B p) := by
  rw [fst_rep, snd_rep, swap_eq, fst_eq, snd_eq]; rfl

/-- The supplied function can observe the two coordinates at any result type.
No property of predicates outside the representing subset is needed. -/
theorem uncurry_rep (C : HOL.Pointed) (k : X → Y → C.carrier) :
    k (Product.fst X Y (pairEmbedding e f p)) (Product.snd X Y (pairEmbedding e f p)) =
      uncurry A B C (fun a b => k (e a) (f b)) p := by
  rw [fst_rep, snd_rep, fst_eq, snd_eq, uncurry_eq]; rfl

theorem curry_rep (C : HOL.Pointed) (k : Product.space X Y → C.carrier) (a : A.carrier) (b : B.carrier) :
    curry A B C (fun q => k (pairEmbedding e f q)) a b = k (Product.rep X Y (e a) (f b)) := by
  rw [curry_eq]; rfl

end Silmaril.Logic.Lem.Library.Structural.Tuple
