module

public import Silmaril.SSA.LexEquations.Region.Defs
import Silmaril.Proofs.SSA.LexEquations.Region

/-! # Neel Krishnaswami's (E3) for lexical regions -/

public section

namespace SSA.LexEquations

open Rgn

variable {S : Sig} {Γ Δ L K : Ctx S} {A B : S.Ty} {ε δ : Eff} {r s : Rgn S Γ L}

/-- Subsumption commutes with renaming. -/
theorem widen_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    widen (a.ren ρ) = (widen a).ren ρ :=
  Proofs.widen_ren a ρ

/-- Subsumption commutes with value substitution. -/
theorem widen_subst (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    widen (a.subst σ) = (widen a).subst σ :=
  Proofs.widen_subst a σ

/-- Subsumption leaves the continuation translation unchanged. -/
theorem C_widen (a : Tm S ε Γ A) {M : S.LTy} (k : Reg S (A :: Γ) M) :
    (widen a).C k = a.C k :=
  Proofs.C_widen a k

/-- Equality at the common upper bound suffices in any continuation. -/
theorem C_congr {a : Tm S ε Γ A} {b : Tm S δ Γ A} (h : SSA.Eqv (widen a) (widen b))
    {M : S.LTy} (k : Reg S (A :: Γ) M) : LEqv (a.C k) (b.C k) :=
  Proofs.C_congr h k

/-- Congruence of both operands of a region let, across effect bounds. -/
theorem inherited_let {a : Tm S ε Γ A} {b : Tm S δ Γ A} {r s : Rgn S (A :: Γ) L}
    (h : SSA.Eqv (widen a) (widen b)) (k : Rgn.Eqv r s) : Rgn.Eqv (let_ a r) (let_ b s) :=
  Proofs.let_congr h k

/-- Congruence of both operands of pair elimination. -/
theorem inherited_letpair {a : Tm S ε Γ (.prod A B)} {b : Tm S δ Γ (.prod A B)}
    {r s : Rgn S (B :: A :: Γ) L} (h : SSA.Eqv (widen a) (widen b)) (k : Rgn.Eqv r s) :
    Rgn.Eqv (letpair a r) (letpair b s) :=
  Proofs.letpair_congr h k

/-- Congruence of a scrutinee and both branches. -/
theorem inherited_case {a : Tm S ε Γ (.sum A B)} {b : Tm S δ Γ (.sum A B)}
    {l l' : Rgn S (A :: Γ) L} {r r' : Rgn S (B :: Γ) L}
    (h : SSA.Eqv (widen a) (widen b)) (hl : Rgn.Eqv l l') (hr : Rgn.Eqv r r') :
    Rgn.Eqv (case a l r) (case b l' r') :=
  Proofs.case_congr h hl hr

/-- Branch congruence for pure arguments equal in λ_iter. -/
theorem inherited_br (x : Var L A) {a b : Tm S .pure Γ A}
    (h : SSA.Eqv a.up b.up) : Rgn.Eqv (br x a) (br x b) :=
  Proofs.br_congr x h

/-- Renaming labels keeps the region in paper syntax. -/
theorem IsPaper.lren (h : IsPaper r) (ρ : Ren L K) : IsPaper (r.lren ρ) :=
  Proofs.paper_lren h ρ

/-- Renaming variables keeps the region in paper syntax. -/
theorem IsPaper.ren (h : IsPaper r) (ρ : Ren Γ Δ) : IsPaper (r.ren ρ) :=
  Proofs.paper_ren h ρ

/-- Substituting pure terms preserves paper syntax. -/
theorem IsPaper.subst (h : IsPaper r) (σ : Subst Γ Δ) : IsPaper (r.subst σ) :=
  Proofs.paper_subst h σ

/-- Substituting paper regions for labels preserves paper syntax. -/
theorem IsPaper.lsubst (h : IsPaper r) (σ : LSubst S Γ L K)
    (hs : ∀ ⦃B : S.Ty⦄ (x : Var L B), IsPaper (σ x)) : IsPaper (r.lsubst σ) :=
  Proofs.paper_lsubst h σ hs

/-- All regions in a derivation have iteration-free expressions. -/
theorem RegionEq.endpoints (h : RegionEq r s) : IsPaper r ∧ IsPaper s :=
  Proofs.region_endpoints h

/-- Derive congruence of branches using Figure 18 β twice. -/
theorem RegionEq.br_congr (x : Var L A) {a b : Tm S .pure Γ A}
    (h : ExprEq .paper a.up b.up) : RegionEq (br x a) (br x b) :=
  Proofs.paper_br_congr x h

/-- Every nonrecursive generator holds for the inherited equality. -/
theorem RegionRule.sound (h : RegionRule r s) : Rgn.Eqv r s :=
  Proofs.region_rule_sound h

/-- (E3) for regions, including the recursive uniformity rule. -/
theorem RegionEq.sound (h : RegionEq r s) : Rgn.Eqv r s :=
  Proofs.region_sound h

/-- Pure let β stays in the unextended theory. -/
theorem RegionEq.beta (v : Tm S .pure Γ A) {r : Rgn S (A :: Γ) L} (h : IsPaper r) :
    RegionEq (.let_ v r) (r.subst₁ v) :=
  .step (.let_beta _ _) ⟨Fragment.fits_up _ v, h⟩ (h.subst _)

end SSA.LexEquations
