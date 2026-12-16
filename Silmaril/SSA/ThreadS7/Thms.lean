module

public import Silmaril.SSA.ThreadS7.Defs
import Silmaril.Proofs.SSA.ThreadS7.Inner

/-! # Directional preservation in Neel Krishnaswami's threaded SSA

New Silmaril proofs about the pinned *ssa-v2* rules. See
`docs/projects/compilers/ssa-thread-s7.md` for the constructor index
and `NOTICES/KrishnaswamiSSA` for source attribution.
-/

public section
noncomputable section

namespace SSA.ThreadS7

section Inner

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

/-- Contract an arrow application with its exact original effect. -/
theorem arrow_beta {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    (bound : E.WkBound) (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.app (.lam r) v) P ε)) :
    CDer Sg E Ax (.reg μ L (r.subst₁ v) P ε) :=
  Arguments.arrow_beta bound d

/-- The reverse of new-inhale. The body works at every location, hence also at a fresh one. -/
theorem inhale_to_new {r : CTm T (.base I.loc :: Γ) l .reg} (names : Function.Surjective I.ofName)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale (.base I.loc) Assn.emp r) P ε)) :
    CDer Sg E Ax (.reg μ L (.new r) P ε) :=
  Arguments.inhale_to_new names d

/-- Introduce a fresh name unused by the continuation. -/
theorem new_discard_expand {r : CTm T Γ l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new r.wk) P ε) :=
  Arguments.new_discard_expand d

/-- Exchange two independent inhales. Only total mode asks for availability. -/
theorem inhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (hq : μ = .tot → Q.Avail) (hr : μ = .tot → R.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) :=
  Arguments.inhale_exchange hq hr d

/-- Exchange two determinate removals under the environment order hypothesis. -/
theorem exhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) :=
  Arguments.exhale_exchange env hq hr d

/-- Move a fresh binder after an independent inhale. -/
theorem new_inhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hq : μ = .tot → Q.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P ε) :=
  Arguments.new_inhale_exchange hq d

/-- Move a fresh binder after an independent, determinate exhale. -/
theorem new_exhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (env : E.LeEnv) (hq : ∀ γ, (Q.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P ε) :=
  Arguments.new_exhale_exchange env hq d

/-- Undo the swap, including the renaming of the body. -/
theorem inhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (hq : μ = .tot → Q.Avail) (hr : μ = .tot → R.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε) :=
  Arguments.inhale_exchange_back hq hr d

/-- Undo the swap of the removals and recover the original body. -/
theorem exhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε) :=
  Arguments.exhale_exchange_back env hq hr d

end Inner

end SSA.ThreadS7
