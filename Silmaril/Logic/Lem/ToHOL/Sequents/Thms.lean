module

public import Silmaril.Logic.Lem.ToHOL.Sequents.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Sequents

/-! # Borrowing HOL proofs at a common specialization -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL.Represents

open Core
open Institution.Metatheory.HOL (room Seq Derivable logic_sound sat_iff_shallow)
open CategoryTheory (Discrete)

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {b : Binding F l} {t : Term F Γ .bool} {u : HOLLight.Tm}
  (e : Represents b 0 t u) (h : Fits l.types Γ [])

theorem sat_iff {tm : TypeModel} (M : Model F) (δ : TyEnv n) :
    (room l.sign).Sat (Discrete.mk (b.model M δ)) (e.sequent h) ↔
    ∀ ξ, t.eval M δ ξ = true :=
  Proofs.sat_iff e h M δ

theorem shallow_iff {tm : TypeModel} (M : Model F) (δ : TyEnv n) :
    (e.sequent h).shallow (b.model M δ) ↔ ∀ ξ, t.eval M δ ξ = true :=
  (sat_iff_shallow _ _).symm.trans (e.sat_iff h M δ)

variable {ps : Set (Sentence F)} {Δ : Set (Seq l.sign)}

/-- All-model HOL consequence suffices. Every premise used must have
a structural translation under the same binding as the conclusion. -/
theorem entails_of_entails (linked : ∀ s ∈ Δ, LinkedPremise b ps s)
    (proof : (room.{0} l.sign).Entails Δ (e.sequent h)) :
    (Core.plain.room F).Entails ps t.close :=
  Proofs.entails_of_entails e h linked proof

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

end Silmaril.Logic.Lem.ToHOL.Represents
