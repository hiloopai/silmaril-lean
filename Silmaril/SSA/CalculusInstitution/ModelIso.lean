module

public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Model.Transport.Thms

/-!
# Changes of representation as morphisms of models

Keep the value category fixed. Use Neel Krishnaswami's indexed Freyd
isomorphisms and transport of interpretations from `Model/Transport`.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd

open CategoryTheory MonoidalCategory _root_.SSA

universe w v u i

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {H : Type i} (K : H → IndexedElgotFreyd.{w} V) (S : Sig)

/-- A choice of effect representation and interpretation over one value category. -/
structure Model where
  bg : H
  interp : Interp S (K bg)

variable {K S}

/-- A morphism carries the actual bijections of computations. It preserves
parameterized iteration and transports the primitive interpretation exactly. -/
structure ModelIso (I J : Model K S) : Type (max w v u i) where
  equiv : (K I.bg).toIndexedFreyd.Equiv (K J.bg).toIndexedFreyd
  map_iter {Δ A B : V} (g : (K I.bg).Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    equiv.fwd ((K I.bg).iter g) = (K J.bg).iter (equiv.fwd g)
  primitives : I.interp.map equiv = J.interp

namespace ModelIso

variable {I J L : Model K S}

def refl (I : Model K S) : ModelIso I I where
  equiv := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  map_iter _ := rfl
  primitives := rfl

def trans (e : ModelIso I J) (f : ModelIso J L) : ModelIso I L where
  equiv :=
    { fwd := fun a => f.equiv.fwd (e.equiv.fwd a)
      inv := fun a => e.equiv.inv (f.equiv.inv a)
      inv_fwd := fun _ => by rw [f.equiv.inv_fwd, e.equiv.inv_fwd]
      fwd_inv := fun _ => by rw [e.equiv.fwd_inv, f.equiv.fwd_inv]
      fwd_reidx := fun _ _ => by rw [e.equiv.fwd_reidx, f.equiv.fwd_reidx]
      fwd_pure := fun _ => by rw [e.equiv.fwd_pure, f.equiv.fwd_pure]
      fwd_bind := fun _ _ => by rw [e.equiv.fwd_bind, f.equiv.fwd_bind]
      fwd_case := fun _ _ => by rw [e.equiv.fwd_case, f.equiv.fwd_case] }
  map_iter g := (congrArg f.equiv.fwd (e.map_iter g)).trans (f.map_iter _)
  primitives := (congrArg (fun A => Interp.map A f.equiv) e.primitives).trans f.primitives

def symm (e : ModelIso I J) : ModelIso J I where
  equiv :=
    { fwd := e.equiv.inv
      inv := e.equiv.fwd
      inv_fwd := e.equiv.fwd_inv
      fwd_inv := e.equiv.inv_fwd
      fwd_reidx := fun _ _ => by
        apply e.equiv.fwd_injective; rw [e.equiv.fwd_inv, e.equiv.fwd_reidx, e.equiv.fwd_inv]
      fwd_pure := fun _ => by
        apply e.equiv.fwd_injective; rw [e.equiv.fwd_inv, e.equiv.fwd_pure]
      fwd_bind := fun _ _ => by
        apply e.equiv.fwd_injective; simp only [e.equiv.fwd_bind, e.equiv.fwd_inv]
      fwd_case := fun _ _ => by
        apply e.equiv.fwd_injective; simp only [e.equiv.fwd_case, e.equiv.fwd_inv] }
  map_iter g := by
    apply e.equiv.fwd_injective
    simp only [e.map_iter, e.equiv.fwd_inv]
  primitives := by
    rw [← e.primitives]
    exact interp_ext rfl (fun _ => .rfl) (fun _ => heq_of_eq (e.equiv.inv_fwd _))

theorem ext {e f : ModelIso I J} (h : @e.equiv.fwd = @f.equiv.fwd)
    (h' : @e.equiv.inv = @f.equiv.inv) : e = f := by
  rcases e with ⟨⟨_, _, _⟩, _⟩; rcases f with ⟨⟨_, _, _⟩, _⟩
  cases h; cases h'; rfl

end ModelIso

instance : Groupoid (Model K S) where
  Hom := ModelIso
  id := ModelIso.refl
  comp := ModelIso.trans
  inv := ModelIso.symm
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp e := ModelIso.ext (by funext Δ A a; exact e.equiv.fwd_inv a)
    (by funext Δ A a; exact e.equiv.fwd_inv a)
  comp_inv e := ModelIso.ext (by funext Δ A a; exact e.equiv.inv_fwd a)
    (by funext Δ A a; exact e.equiv.inv_fwd a)

end Silmaril.SSA.CalculusInstitution.Freyd
