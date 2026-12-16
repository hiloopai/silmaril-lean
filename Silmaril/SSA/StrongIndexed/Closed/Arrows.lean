module

public import Silmaril.SSA.StrongIndexed.Closed.Defs
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Linear

/-! # Contextual homomorphisms and free extensions -/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {T : StrongMonad V} {Γ Δ X : V} {P Q R : T.toMonad.Algebra}

/-- Restriction to the generators and extension by strength are mutually inverse. -/
def generators (Γ X : V) (Q : T.toMonad.Algebra) :
    Arr Γ (T.toMonad.free.obj X) Q ≃ (Γ ⊗ X ⟶ Q.A) where
  toFun f := Γ ◁ T.unit X ≫ f.val
  invFun f := ⟨extend Q f, by exact Proofs.extend_linear f⟩
  left_inv f := by exact Subtype.ext (Proofs.linear_extend f)
  right_inv f := by exact Proofs.extend_unit f

def reidx (u : Δ ⟶ Γ) (f : Arr Γ P Q) : Arr Δ P Q :=
  ⟨u ▷ _ ≫ f.val, by exact Proofs.reidx_linear u f.property⟩

def const (Γ : V) (f : P ⟶ Q) : Arr Γ P Q :=
  ⟨snd Γ P.A ≫ f.f, by exact Proofs.const_linear f⟩

def comp (f : Arr Γ P Q) (g : Arr Γ Q R) : Arr Γ P R :=
  ⟨seq f.val g.val, by exact Proofs.seq_linear f g⟩

@[simp] theorem reidx_const (u : Δ ⟶ Γ) (f : P ⟶ Q) :
    reidx u (const Γ f) = const Δ f :=
  Subtype.ext (whiskerRight_snd_assoc _ _ _)

@[simp] theorem comp_const (f : Arr Γ P Q) (g : Q ⟶ R) :
    (comp f (const Γ g)).val = f.val ≫ g.f :=
  lift_snd_assoc _ _ _

@[simp] theorem const_comp (f : P ⟶ Q) (g : Arr Γ Q R) :
    (comp (const Γ f) g).val = Γ ◁ f.f ≫ g.val := by
  simp [comp, const, seq, ← lift_whiskerLeft]

theorem reidx_comp (u : Δ ⟶ Γ) (f : Arr Γ P Q) (g : Arr Γ Q R) :
    reidx u (comp f g) = comp (reidx u f) (reidx u g) := by
  apply Subtype.ext
  simp [reidx, comp, seq, comp_lift_assoc]

theorem assoc {S : T.toMonad.Algebra} (f : Arr Γ P Q) (g : Arr Γ Q R) (h : Arr Γ R S) :
    comp (comp f g) h = comp f (comp g h) := by
  apply Subtype.ext
  simp [comp, seq, comp_lift_assoc]

end Silmaril.SSA.StrongIndexed.Closed
