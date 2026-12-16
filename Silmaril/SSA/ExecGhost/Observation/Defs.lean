module

public import Silmaril.SSA.ExecGhost.Runs.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms

/-!
# Observations at a precondition

Neel Krishnaswami, *ssa-v2*, decisions 41 and 45.
See NOTICES/KrishnaswamiSSA. These are new Silmaril definitions.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom SepAlg

variable {𝔸 W A Sorts : Type} {El : Sorts → Type} {S : ActSig}
  [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]
  [∀ s, Nominal 𝔸 (El s)]

/-- Only observations are erasable. The older state-changing ghost
formers are outside this language. Specification actions survive erasure. -/
noncomputable def kinds (exec : S.Kind → Prop) : (ghostSig 𝔸 S El W).Kind → Kind
  | .inl k => open Classical in if exec k then .run else .spec
  | .inr (.observe _) => .observe
  | .inr _ => .excluded

/-- The witness occurs on some subpart of the current whole. -/
def Witness (P : Fam 𝔸 A W) (w : W) (e : A) : Prop :=
  ∃ g h, Join g h w ∧ h ∈ P.sat e

/-- Uniqueness is needed only at wholes satisfying the precondition.
Different decompositions are allowed. -/
def Determines (P : Fam 𝔸 A W) (w : W) (e : A) : Prop :=
  Witness P w e ∧ ∀ a, Witness P w a → a = e

end SSA.ExecGhost
