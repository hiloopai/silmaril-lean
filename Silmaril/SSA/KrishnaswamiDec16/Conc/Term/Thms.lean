module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Term.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Term

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Term.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace CTmD16

variable {T : ThrModelD16 I}

/-- (M0): the denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTmD16 T Γ l P) →
    (γ : I.env Γ) → CSemRel T π l P (t.den γ) (t.den (π • γ)) :=
  @proof_den_smul 𝔸 _ _ S W _ I T π

/-- The names of the environment support the tree of a region. -/
theorem supports_den {Γ : Ctx S} {l : S.LTy} (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.den γ) := fun π hπ => by
  have h : π • r.den γ = r.den (π • γ) := den_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

/-- The names of the environment support the trees of a label term. -/
theorem funSupports_den {Γ : Ctx S} {l k : S.LTy} (t : CTmD16 T Γ l (.lab k)) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (t.den γ) := fun π hπ e => by
  have h : π • t.den γ e = t.den (π • γ) (π • e) := den_smul π t γ e
  rw [h, smul_eq_of_fixes_supp hπ]

end CTmD16

end Ref

end SSA
