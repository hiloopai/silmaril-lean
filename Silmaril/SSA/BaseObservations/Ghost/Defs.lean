module

public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms
public import Silmaril.SSA.AssertionPowerset.Framed.Thms

/-! Preconditions for Neel Krishnaswami's λ_lab ghost steps (§3.8).
Silmaril additions. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.BaseObservations

open Nom SepAlg
open Silmaril.SSA.AssertionPowerset (wand)

variable {𝔸 A W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- The unrestricted separating implication from §3.8. -/
def wandPre (F : Fam 𝔸 A W) (Q : Set (A × W)) : Set W :=
  {h | ∀ x, h ∈ wand (F.sat x) {t | (x, t) ∈ Q}}

/-- Test additions at representatives whose private names are fresh for the
owned input and for a finite support of the postcondition. -/
def inhalePre (F : Fam 𝔸 A W) (Q : Set (A × W)) (D : Finset 𝔸) : Set W :=
  {h | ∀ x p t, p ∈ F.sat x → Join h p t →
    Disjoint (supp (𝔸 := 𝔸) (x, p) \ supp F) (supp h ∪ D) → (x, t) ∈ Q}

/-- A successful split with the postcondition on the remainder. -/
def exhalePre (F : Fam 𝔸 A W) (Q : Set (A × W)) : Set W :=
  {h | ∃ x r p, Join r p h ∧ p ∈ F.sat x ∧ (x, r) ∈ Q}

/-- A successful split with the postcondition on the original input. -/
def observePre (F : Fam 𝔸 A W) (Q : Set (A × W)) : Set W :=
  {h | ∃ x r p, Join r p h ∧ p ∈ F.sat x ∧ (x, h) ∈ Q}

/-- A location-valued inhale of emp. The family itself names no locations. -/
noncomputable def names (𝔸 W : Type) [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] :
    Fam 𝔸 𝔸 W :=
  ⟨fun _ => {emp}, ∅, by
    intro π _ _
    rw [Set.smul_set_singleton, NomSepAlg.smul_emp]⟩

/-- The two unrestricted formulas of §3.8 in the Boolean interpretation.
For exhale test the remainder. For observe (keep = true) test the input. -/
def splitPre (keep : Bool) (F : Fam 𝔸 A W) (Q : Set (A × W)) : Set W :=
  {h | (∃ x r p, Join r p h ∧ p ∈ F.sat x) ∧
    ∀ x r p, Join r p h → p ∈ F.sat x → (x, if keep then h else r) ∈ Q}

/-- The owned input supplies a split. Further witnesses can appear when
a frame is added. Test all such splits with private names fresh for Q. -/
def framedPre (keep : Bool) (F : Fam 𝔸 A W) (Q : Set (A × W)) (D : Finset 𝔸) : Set W :=
  {h | (∃ x r p, Join r p h ∧ p ∈ F.sat x) ∧
    ∀ g w, Join h g w → ∀ x r p, Join r p w → p ∈ F.sat x →
      Disjoint (supp (𝔸 := 𝔸) x \ (supp F ∪ supp w)) D →
      ∃ t, Join t g (if keep then w else r) ∧ (x, t) ∈ Q}

/-- Postcondition on the result and the owned heap of a refill. -/
def outputs (F : Fam 𝔸 A W) : Set (A × W) := {v | v.2 ∈ F.sat v.1}

end SSA.BaseObservations
