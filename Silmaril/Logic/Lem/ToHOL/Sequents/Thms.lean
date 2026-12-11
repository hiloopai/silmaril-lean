module

public import Silmaril.Logic.Lem.ToHOL.Sequents.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Sequents

/-! # Borrowing HOL proofs at a common specialization -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core
open Institution.Metatheory.HOL (room Seq Derivable logic_sound sat_iff_shallow)
open CategoryTheory (Discrete)

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {b : Binding F l} {t : Term F Γ .bool} {u : HOLLight.Tm}

universe w

namespace Representation

variable {tm : TypeModel} {M : Model F} {δ : TyEnv n} {N : HOLLight.Model.{w} l.sig}
  (R : Representation b M δ N) (e : Represents b 0 t u) (h : Fits l.types Γ [])

include R

theorem sat_iff :
    (room l.sign).Sat (Discrete.mk N) (e.sequent h) ↔ ∀ ξ, t.eval M δ ξ = true :=
  Proofs.sat_iff e h R

theorem shallow_iff : (e.sequent h).shallow N ↔ ∀ ξ, t.eval M δ ξ = true :=
  (sat_iff_shallow N _).symm.trans (R.sat_iff e h)

theorem equation_iff {a : Ty n} {p q : Term F Γ a} {x y : HOLLight.Tm}
    (left : Represents b 0 p x) (right : Represents b 0 q y) :
    (room l.sign).Sat (Discrete.mk N) (left.equation right h) ↔
      ∀ ξ, p.eval M δ ξ = q.eval M δ ξ :=
  Proofs.equation_iff h R left right

end Representation

variable {ps : Set (Sentence F)} {Δ A : Set (Seq l.sign)}

/-- A bare specialization can always use the canonical model. -/
theorem Binding.realizable_empty (b : Binding F l) (ps : Set (Sentence F)) :
    b.Realizable.{0} ps ∅ :=
  fun M _ δ => ⟨_, ⟨b.representation M.terms δ⟩, fun _ hs => hs.elim⟩

/-- Add linked premises without changing the witness for the other assumptions. -/
theorem Binding.Realizable.union_linked (ha : b.Realizable.{w} ps A)
    (linked : ∀ s ∈ Δ, LinkedPremise b ps s) :
    b.Realizable.{w} ps (A ∪ Δ) :=
  Proofs.realizable_union ha linked

namespace Represents

variable (e : Represents b 0 t u) (h : Fits l.types Γ [])

theorem sat_iff {tm : TypeModel} (M : Model F) (δ : TyEnv n) :
    (room l.sign).Sat (Discrete.mk (b.model M δ)) (e.sequent h) ↔
    ∀ ξ, t.eval M δ ξ = true :=
  (b.representation M δ).sat_iff e h

theorem shallow_iff {tm : TypeModel} (M : Model F) (δ : TyEnv n) :
    (e.sequent h).shallow (b.model M δ) ↔ ∀ ξ, t.eval M δ ξ = true :=
  (sat_iff_shallow _ _).symm.trans (e.sat_iff h M δ)

/-- A representation for each source model and assignment suffices for
borrowing. The chosen HOL models need not be canonical or natural. -/
theorem entails_of_realizable (realize : b.Realizable.{w} ps Δ)
    (proof : (room.{w} l.sign).Entails Δ (e.sequent h)) :
    (Core.plain.room F).Entails ps t.close := by
  intro M hp δ
  obtain ⟨N, ⟨R⟩, hN⟩ := realize M hp δ
  exact (R.sat_iff e h).mp (proof (Discrete.mk N) hN)

theorem entails_of_derivable_with (realize : b.Realizable.{w} ps A)
    (linked : ∀ s ∈ Δ, LinkedPremise b ps s)
    (proof : Derivable l.sign (A ∪ Δ) (e.sequent h)) :
    (Core.plain.room F).Entails ps t.close :=
  e.entails_of_realizable h (realize.union_linked linked) (logic_sound _ _ _ proof)

/-- All-model HOL consequence suffices. Every premise used must have
a structural translation under the same binding as the conclusion. -/
theorem entails_of_entails (linked : ∀ s ∈ Δ, LinkedPremise b ps s)
    (proof : (room.{0} l.sign).Entails Δ (e.sequent h)) :
    (Core.plain.room F).Entails ps t.close :=
  e.entails_of_realizable h (Set.empty_union Δ ▸ (b.realizable_empty ps).union_linked linked) proof

theorem entails_of_derivable (linked : ∀ s ∈ Δ, LinkedPremise b ps s)
    (proof : Derivable l.sign Δ (e.sequent h)) :
    (Core.plain.room F).Entails ps t.close :=
  e.entails_of_entails h linked (logic_sound _ _ _ proof)

/-- A proof may extend the HOL signature by unconstrained fresh symbols. -/
theorem entails_of_derivable_extension {S : Institution.Metatheory.HolSig} (ext : l.sign ≤ S)
    (linked : ∀ s ∈ Δ, LinkedPremise b ps s)
    (proof : Derivable S (Seq.map ext '' Δ) ((e.sequent h).map ext)) :
    (Core.plain.room F).Entails ps t.close :=
  e.entails_of_entails h linked
    ((Institution.Metatheory.HOL.entails_map_iff ext _ _).mpr (logic_sound _ _ _ proof))

end Represents
end Silmaril.Logic.Lem.ToHOL
