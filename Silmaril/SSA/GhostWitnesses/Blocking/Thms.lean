module

public import Silmaril.SSA.ResourceLaws.Refill.Thms

import Silmaril.Proofs.SSA.GhostWitnesses.Blocking

/-! Exact blocking test for Neel Krishnaswami's sequential ghost machine,
theory §§5.2–3, 8.4. No change to the effect algebra. -/

public section

namespace SSA.GhostWitnesses

open Nom SepAlg Machine Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty}
  (Q : Assn I Γ) (R : Assn I (A :: Γ)) (γ : I.env Γ)

/-- A blocking path exists exactly when some removal leaves no nominal
refill. Ambiguous removals are allowed. An impossible exhale faults. -/
theorem blocked_iff (he : I.mach.Equivariant) (w : W) :
    I.M.Blocked ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => I.inhale A (R.fam γ)) w ↔
      ∃ g p, p ∈ Q.sat γ ∧ Join g p w ∧ inhaleSet (R.fam γ) g = ∅ :=
  Proofs.blocked_iff Q R γ he w

/-- W2 makes room necessary as well as sufficient to exclude every
blocking path of the refill, across environments and whole states. -/
theorem room_nonblocking (he : I.mach.Equivariant) (h2 : NomSepAlg.W2 𝔸 W) :
    Q.Room R ↔ ∀ γ w, ¬ I.M.Blocked
      ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => I.inhale A (R.fam γ)) w :=
  Proofs.room_nonblocking Q R he h2

/-- Havoc alone never blocks under W2. This does not certify safety
without an owned part, or nonblocking of the continuation. -/
theorem havoc_never_blocked (he : I.mach.Equivariant) (h2 : NomSepAlg.W2 𝔸 W) (w : W) :
    ¬ I.M.Blocked (I.havocT (Q.wk.fam γ)) w :=
  Proofs.havoc_never_blocked Q γ he h2 w

end SSA.GhostWitnesses
