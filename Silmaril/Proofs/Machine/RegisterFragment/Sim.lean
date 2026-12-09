module

public import Silmaril.Machine.RegisterFragment.Sim.Defs

/-!
# Proofs: simulations of register fragments

Restated in `Silmaril/Machine/RegisterFragment/Sim/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterFragment.Sim

open CategoryTheory
open Silmaril.Machine
open Silmaril.Machine.RegisterFragment

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

omit [LawfulFunctor M] in
theorem refl (L : Relator M) (X : Frag M) : Sim L X X Eq Eq := by
  rintro j _ rfl c _ rfl
  exact L.rel_eq _

omit [LawfulFunctor M] in
theorem comp {L : Relator M} {C B A : Frag M} {P : C.Inst → B.Inst → Prop}
    {P' : B.Inst → A.Inst → Prop} {R : C.State → B.State → Prop}
    {R' : B.State → A.State → Prop}
    (h : Sim L C B P R) (h' : Sim L B A P' R') :
    Sim L C A (Relation.Comp P P') (Relation.Comp R R') := by
  rintro j k ⟨i, hji, hik⟩ c a ⟨b, hcb, hba⟩
  exact L.rel_comp (h j i hji c b hcb) (h' i k hik b a hba)

omit [LawfulFunctor M] in
theorem mono {L : Relator M} {C A : Frag M} {P P' : C.Inst → A.Inst → Prop}
    {R : C.State → A.State → Prop} (h : Sim L C A P R) (hP : ∀ j i, P' j i → P j i) :
    Sim L C A P' R :=
  fun j i hji => h j i (hP j i hji)

theorem hom_sim (L : Relator M) {X Y : Frag M} (f : X ⟶ Y) :
    Sim L Y X (fun j i => f.reindex j = i) (fun s r => f.frame.get s = r) := by
  rintro j _ rfl s _ rfl
  rw [f.sem_eq j]
  refine L.rel_map_left (f.frame.put s) (L.rel_mono ?_ (L.rel_eq _))
  rintro a _ rfl
  exact f.frame.get_put s a

theorem hom_simRev (L : Relator M) {X Y : Frag M} (f : X ⟶ Y) :
    Sim L X Y (fun i j => f.reindex j = i) (fun r s => f.frame.get s = r) := by
  rintro _ j rfl _ s rfl
  rw [f.sem_eq j]
  refine L.rel_map_right (f.frame.put s) (L.rel_mono ?_ (L.rel_eq _))
  rintro a _ rfl
  exact f.frame.get_put s a

end Silmaril.Proofs.Machine.RegisterFragment.Sim
