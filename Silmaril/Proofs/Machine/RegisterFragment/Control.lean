module

public import Silmaril.Machine.RegisterFragment.Control.Defs

/-!
# Proofs: reified addresses and simulations

Restated in `Silmaril/Machine/RegisterFragment/Control/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterFragment.Control

open CategoryTheory
open Silmaril.Machine
open Silmaril.Machine.RegisterFragment

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

theorem reifySim (L : Relator M) {X Y : CFrag M} (f : X ⟶ Y) :
    Sim L (CFrag.reifyObj Y) (CFrag.reifyObj X) (fun j i => f.reindex j = i)
      (fun p q => f.frame.get p.1 = q.1 ∧ p.2 = f.addr q.2) := by
  rintro j _ rfl ⟨s, b⟩ ⟨r, a⟩ ⟨hsr, -⟩
  dsimp only at hsr
  subst hsr
  refine (congrArg (fun x => L.rel (fun p q => f.frame.get p.1 = q.1 ∧ p.2 = f.addr q.2) x
    (X.sem (f.reindex j) (f.frame.get s))) (f.sem_eq j s)).mpr ?_
  refine L.rel_map_left (CFrag.outMap f.frame f.addr s) (L.rel_mono ?_ (L.rel_eq _))
  rintro q _ rfl
  exact ⟨f.frame.get_put s q.1, rfl⟩

theorem reifyRel_total_iff {X Y : CFrag M} (f : X ⟶ Y) [Nonempty Y.State] :
    (∀ p : Y.State × Y.Addr, ∃ q : X.State × X.Addr,
      f.frame.get p.1 = q.1 ∧ p.2 = f.addr q.2) ↔ Function.Surjective f.addr := by
  constructor
  · intro h b
    obtain ⟨q, -, hq⟩ := h (Classical.arbitrary Y.State, b)
    exact ⟨q.2, hq.symm⟩
  · rintro h ⟨s, b⟩
    obtain ⟨a, ha⟩ := h b
    exact ⟨(f.frame.get s, a), rfl, ha.symm⟩

omit [LawfulFunctor M] in
theorem reify_sim_forget (L : Relator M) (X : CFrag M) :
    Sim L (CFrag.reifyObj X) (CFrag.forgetObj X) Eq (fun p s => p.1 = s) := by
  rintro j _ rfl ⟨s, a⟩ _ rfl
  exact L.rel_map_right Prod.fst (L.rel_mono (fun _ _ h => congrArg Prod.fst h) (L.rel_eq _))

omit [LawfulFunctor M] in
theorem forget_sim_reify (L : Relator M) (X : CFrag M) :
    Sim L (CFrag.forgetObj X) (CFrag.reifyObj X) Eq (fun s p => s = p.1) := by
  rintro j _ rfl _ ⟨s, a⟩ rfl
  exact L.rel_map_left Prod.fst (L.rel_mono (fun _ _ h => congrArg Prod.fst h) (L.rel_eq _))

end Silmaril.Proofs.Machine.RegisterFragment.Control
