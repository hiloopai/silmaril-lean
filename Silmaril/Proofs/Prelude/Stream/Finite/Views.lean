module

public import Silmaril.Prelude.Stream.Finite.Views.Defs
import Silmaril.Prelude.Stream.Finite.Thms

public section

namespace Silmaril.Proofs.Prelude.Stream.Finite

open Silmaril.Streams

variable {α : Type} {rep : StreamRepresentation α}

theorem toRaw_ofRaw (s : FiniteRaw) : (FiniteView.ofRaw rep s).toRaw = s := by
  cases s
  simp [FiniteView.ofRaw, FiniteView.toRaw, rep.decode_encode]

theorem ofRaw_toRaw (s : FiniteView rep) : FiniteView.ofRaw rep s.toRaw = s := by
  cases s with
  | mk stream bitLength coherent =>
    simp [FiniteView.ofRaw, FiniteView.toRaw, coherent]

theorem prefix_left_inv (rep : StreamRepresentation α) (q : Quotient (FiniteView.prefixSetoid rep)) :
    Quotient.mk (FiniteView.prefixSetoid rep)
        (FiniteView.ofRaw rep (FiniteValid.ofList
          (Quotient.lift FiniteView.toList (fun _ _ h => h) q)).toFiniteRaw) = q := by
  induction q using Quotient.ind with
  | _ s =>
    apply Quotient.sound
    change (FiniteView.ofRaw rep (FiniteValid.ofList s.toList).toFiniteRaw).toList = s.toList
    rw [FiniteView.toList, toRaw_ofRaw]
    exact FiniteValid.toList_ofList s.toList

theorem prefix_right_inv (rep : StreamRepresentation α) (xs : List Bool) :
    (FiniteView.ofRaw rep (FiniteValid.ofList xs).toFiniteRaw).toList = xs := by
  rw [FiniteView.toList, toRaw_ofRaw]
  exact FiniteValid.toList_ofList xs

end Silmaril.Proofs.Prelude.Stream.Finite
