module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Term

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Term.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace CTm

variable {T : ThrModel I 𝒩}

/-- (M0): the denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm T Γ ξ l P) →
    (γ : I.env Γ) → CSemRel T π l P (t.den γ) (t.den (π • γ)) :=
  @proof_den_smul 𝔸 _ _ S 𝒟 𝒩 W _ I T π

/-- The names of the environment support the tree of a region. -/
theorem supports_den {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.den γ) := fun π hπ => by
  have h : π • r.den γ = r.den (π • γ) := den_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

/-- The names of the environment support the trees of a label term. -/
theorem funSupports_den {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (t : CTm T Γ ξ l (.lab k))
    (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (t.den γ) := fun π hπ e => by
  have h : π • t.den γ e = t.den (π • γ) (π • e) := den_smul π t γ e
  rw [h, smul_eq_of_fixes_supp hπ]

/-- The names of the environment support the trees of a region with one more variable, of either
marking, as a function of the value of the variable. -/
theorem funSupports_body {Γ : Ctx S} {A : S.Ty} {ξ : Comp (A :: Γ)} {l : S.LTy}
    (r : CTm T (A :: Γ) ξ l .reg) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a : I.ty A => r.den (γ, a) :=
  proof_funSupports_body r γ

end CTm

end Ref

end SSA.Designated
