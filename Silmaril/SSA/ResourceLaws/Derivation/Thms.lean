module

public import Silmaril.SSA.BaseStructure.Thms
public import Silmaril.SSA.FixIgnores.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Derivation

/-! Neel Krishnaswami's λ_lab with assertions, theory §5.5 (M9).
New derivations in his original rule system. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode}

/-- Havoc preserves both modes, including totality without global availability. -/
theorem havoc_typed (g : EffectSubst 𝓔) {P Q : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ}
    (hq : Silmaril.SSA.FixIgnores.Precise Q) (d : Der Sg 𝓔 (.reg m L r (P.star Q) ε)) :
    Der Sg 𝓔 (.reg m L (RTm.havoc Q r) (P.star Q)
      (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.inhale ε))) :=
  Proofs.havoc_typed g hq d

/-- A region equation lifts through both ghost steps with the same precise part. -/
theorem havoc_cong (g : EffectSubst 𝓔) {P Q : Assn I Γ} {r u : RTm I Γ l .reg}
    (hq : Silmaril.SSA.FixIgnores.Precise Q) (d : Der Sg 𝓔 (.eqReg L r u (P.star Q))) :
    Der Sg 𝓔 (.eqReg L (RTm.havoc Q r) (RTm.havoc Q u) (P.star Q)) :=
  Proofs.havoc_cong g hq d

/-- A single continuation typing suffices for the base idempotence rule. -/
theorem havoc_idem (g : EffectSubst 𝓔) {P Q : Assn I Γ} {r : RTm I Γ l .reg} {ε : 𝓔.E Γ}
    (hq : Silmaril.SSA.FixIgnores.Precise Q) (d : Der Sg 𝓔 (.reg .part L r (P.star Q) ε)) :
    Der Sg 𝓔 (.eqReg L (RTm.havoc Q (RTm.havoc Q r)) (RTm.havoc Q r) (P.star Q)) :=
  Proofs.havoc_idem g hq d

/-- A single continuation typing gives both endpoint typings of new-inhale.
The continuation need not ignore the returned location. -/
theorem derive_new_inhale (surj : Function.Surjective I.ofName)
    {r : RTm I (.base I.loc :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (d : Der Sg 𝓔 (.reg .part L.wk r P.wk (𝓔.wk ε))) :
    Der Sg 𝓔 (.eqReg L (.new r) (.inhale (.base I.loc) .emp r) P) :=
  Proofs.derive_new_inhale surj d

variable {P Q : Assn I (A :: Γ)} {t u : RTm I Γ l (.lab (.arr A))}

/-- M9(a) with the argument-context typing explicit. Only effects are forgotten. -/
theorem hv_typed (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (ht : Der Sg 𝓔 (.lab m (L.wk (A := A)) t.wk (inv P Q).wk)) :
    Der Sg 𝓔 (.lab m L (hv Q t) (inv P Q)) :=
  Proofs.hv_typed g hq ht

/-- No weakening of an equation at the argument type is required for this cut. -/
theorem hv_cong (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (ht : Der Sg 𝓔 (.lab .part L t (inv P Q))) (hu : Der Sg 𝓔 (.lab .part L u (inv P Q)))
    (ht' : Der Sg 𝓔 (.lab .part L (hv Q t) (inv P Q)))
    (hu' : Der Sg 𝓔 (.lab .part L (hv Q u) (inv P Q)))
    (d : Der Sg 𝓔 (.eqLab L t u (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (hv Q t) (hv Q u) (inv P Q)) :=
  Proofs.hv_cong g hq ht hu ht' hu' d

end SSA.ResourceLaws
