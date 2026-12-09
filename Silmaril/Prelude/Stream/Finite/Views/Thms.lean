module

public import Silmaril.Prelude.Stream.Finite.Views.Defs
public import Silmaril.Prelude.Stream.Finite.Thms
import Silmaril.Proofs.Prelude.Stream.Finite.Views

/-! # Prefix quotients for coherent stream views -/

@[expose] public section

namespace Silmaril.Streams.FiniteView

variable {α : Type} {rep : StreamRepresentation α}

@[simp] theorem toRaw_ofRaw (s : FiniteRaw) : (ofRaw rep s).toRaw = s :=
  Proofs.Prelude.Stream.Finite.toRaw_ofRaw s

@[simp] theorem ofRaw_toRaw (s : FiniteView rep) : ofRaw rep s.toRaw = s :=
  Proofs.Prelude.Stream.Finite.ofRaw_toRaw s

/-- Each coherent representation recovers exactly the same raw finite values. -/
def rawEquiv (rep : StreamRepresentation α) : FiniteView rep ≃ FiniteRaw :=
  ⟨toRaw, ofRaw rep, ofRaw_toRaw, toRaw_ofRaw⟩

theorem prefixSetoid_iff (s t : FiniteView rep) :
    (prefixSetoid rep).r s t ↔
      s.bitLength = t.bitLength ∧
        ∀ i, i < s.bitLength → s.toRaw.bits.get i = t.toRaw.bits.get i :=
  s.toRaw.toList_eq_iff t.toRaw

/-- Quotienting by prefix observation retains exactly the finite list of bits. -/
def prefixQuotientEquiv (rep : StreamRepresentation α) :
    Quotient (prefixSetoid rep) ≃ List Bool where
  toFun := Quotient.lift toList (fun _ _ h => h)
  invFun := fun xs => Quotient.mk _ (ofRaw rep (FiniteValid.ofList xs).toFiniteRaw)
  left_inv := by exact Proofs.Prelude.Stream.Finite.prefix_left_inv rep
  right_inv := by exact Proofs.Prelude.Stream.Finite.prefix_right_inv rep

end Silmaril.Streams.FiniteView

namespace Silmaril.Streams.ZeroWidthView

/-- A width-zero stream has one observation, represented by the empty prefix. -/
def prefixQuotientEquiv : Quotient prefixSetoid ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => Quotient.mk _ (⟨fun _ => 0⟩ : ZeroWidthView)
  left_inv := Quotient.ind (fun _ => Quotient.sound rfl)
  right_inv := fun u => by cases u; rfl

end Silmaril.Streams.ZeroWidthView
