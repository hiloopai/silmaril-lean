module

public import Silmaril.SSA.FixIgnores.Thms
public import Silmaril.SSA.LocalOutcomes.Independence.Thms
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Refill

/-! Neel Krishnaswami's λ_lab with assertions, theory §§5.2–5.4 and 8.4.
New proofs for the original ghost machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref LocalOutcomes Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Exactly when a nominal inhale can step, even if compatible parts mention old names. -/
theorem inhale_iff (h2 : NomSepAlg.W2 𝔸 W) (F : Fam 𝔸 X W) (w : W) :
    (inhaleSet F w).Nonempty ↔ ∃ x p, p ∈ F.sat x ∧ ∃ v, Join w p v :=
  Proofs.inhale_iff h2 F w

/-- Room is necessary and sufficient for a nonempty refill at every possible remainder. -/
theorem room_iff (h2 : NomSepAlg.W2 𝔸 W) (P : Assn I Γ) (Q : Assn I (A :: Γ)) :
    P.Room Q ↔ ∀ γ p, p ∈ P.sat γ → ∀ g w, Join g p w → (inhaleSet (Q.fam γ) g).Nonempty :=
  Proofs.room_iff h2 P Q

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 𝔸 W)
  (h2 : NomSepAlg.W2 𝔸 W) {P Q R : Assn I Γ} (γ : I.env Γ)

include he hi h1 h2 in
/-- Availability only at the remainder suffices. The private names of the refill vanish. -/
theorem cancel_at (hq : Precise Q) {g : W}
    (room : ∃ q ∈ Q.sat γ, ∃ w, Join g q w) {r : I.T X} {d : Finset 𝔸}
    (hr : Supports (↑d : Set 𝔸) r) :
    I.M.out ((I.inhale .unit (Q.wk.fam γ)).bind fun _ =>
      (I.exhale .unit (Q.wk.fam γ)).bind fun _ => r) g = I.M.out r g :=
  Proofs.cancel_at he hi h1 h2 γ hq room hr

include he hi h1 h2 in
/-- Discard an intermediate refill. The last exhale may forget information
about the refilled part. Room is relative to the part removed first. -/
theorem discard_refill (hp : Precise P) (hr : Precise R) (hqr : Q.Entails R)
    (room : P.Room (Q.wk (A := .unit))) {r : I.T X} {a : Finset 𝔸}
    (hs : Supports (↑a : Set 𝔸) r) :
    I.M.Agree ((I.exhale .unit (P.wk.fam γ)).bind fun _ =>
      (I.inhale .unit (Q.wk.fam γ)).bind fun _ => (I.exhale .unit (R.wk.fam γ)).bind fun _ => r)
      ((I.exhale .unit (P.wk.fam γ)).bind fun _ => r) (P.sat γ) :=
  Proofs.discard_refill he hi h1 h2 γ hp hr hqr room hs

include he hi h1 in
theorem exhale_commutes (hq : Precise Q) {c : I.T X} {r : X → I.T Y}
    {s t : Finset 𝔸} {D : Set W} (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑t : Set 𝔸) r) (hl : Local I.M c D)
    (hn : ∀ p ∈ D, I.M.Diverges c p ∨ ∃ o, I.M.ExitsTo c p o) :
    I.M.Agree ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => c.bind r)
      (c.bind fun x => (I.exhale .unit (Q.wk.fam γ)).bind fun _ => r x)
      (star (Q.sat γ) D) :=
  Proofs.exhale_commutes he hi h1 γ hq hc hr hl hn

include he hi h1 h2 in
/-- Havoc before a disjoint local prefix disappears if repeated afterwards.
The prefix may free cells, make choices or diverge. -/
theorem havoc_past (hq : Precise Q) {c : I.T X} {r : X → I.T Y}
    {s t u : Finset 𝔸} {D : Set W} (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑t : Set 𝔸) r) (hD : Supports (↑u : Set 𝔸) D) (hl : Local I.M c D)
    (hn : ∀ p ∈ D, I.M.Diverges c p ∨ ∃ o, I.M.ExitsTo c p o) :
    I.M.Agree ((I.havocT (Q.wk.fam γ)).bind fun _ =>
      c.bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r x)
      (c.bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r x)
      (star (Q.sat γ) D) :=
  Proofs.havoc_past he hi h1 h2 γ hq hc hr hD hl hn

end SSA.ResourceLaws
