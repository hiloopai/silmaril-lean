module

public import Silmaril.Logic.Isabelle.Logics.CCL.Sets.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Sets.Correspondence

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

variable {s t a b : Term}

theorem pair_eq : cls (.pair s t) = cls (.pair a b) ↔ Equiv s a ∧ Equiv t b :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.pair_eq

theorem gen_mono (q : Bool) : Monotone (gen q) :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.gen_mono q

/-- Weak-head simulation agrees with Isabelle's greatest fixed point on program pairs. -/
theorem PO_iff : Below s t ↔ edge PO s t := Proofs.Logic.Isabelle.Logics.CCL.Sets.PO_iff

/-- Bisimulation agrees with the two-sided generator on the same carrier. -/
theorem EQ_iff : Equiv s t ↔ edge EQ s t := Proofs.Logic.Isabelle.Logics.CCL.Sets.EQ_iff

theorem sim_shape {R : Set Program} : SIM R s t ↔ Shape R s t :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.sim_shape

theorem gen_iff (q : Bool) {R : Set Program} :
    edge (gen q R) s t ↔ (Equiv s .bot ∧ (q = true → Equiv t .bot)) ∨ Shape R s t :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.gen_iff q

variable {α : Type*} {f : Set α → Set α} {A : Set α}

theorem lfp_native (F : Set α →o Set α) : lfp F = F.lfp := rfl
theorem gfp_native (F : Set α →o Set α) : gfp F = F.gfp := rfl

theorem lfp_Tarski (m : Monotone f) : lfp f = f (lfp f) := (OrderHom.mk _ m).map_lfp.symm
theorem gfp_Tarski (m : Monotone f) : gfp f = f (gfp f) := (OrderHom.mk _ m).map_gfp.symm

theorem induct (m : Monotone f) (h : f (lfp f ∩ A) ⊆ A) : lfp f ⊆ A :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.induct m h

theorem coinduct (h : A ⊆ f A) : A ⊆ gfp f := le_sSup h

theorem coinduct2 (m : Monotone f) (h : A ⊆ f A ∪ gfp f) : A ⊆ gfp f :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.coinduct2 m h

theorem coinduct3 (m : Monotone f) (h : A ⊆ f (closure f A)) : A ⊆ gfp f :=
  Proofs.Logic.Isabelle.Logics.CCL.Sets.coinduct3 m h

end Silmaril.Logic.Isabelle.Logics.CCL
