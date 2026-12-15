module

public import Silmaril.SSA.Krishnaswami.Lex.Rules.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Rules

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ : Ctx S} {L N : Ctx S} {A B C : S.Ty}

/-! ## Binary let -/

/-- let₂-pair: `let (x, y) = (a, b); r ≈ let x = a; let y = b; r`. -/
theorem letpair_pair {ε : Eff} (a : Tm S ε Γ A) (b : Tm S ε Γ B) (r : Rgn S (B :: A :: Γ) L) :
    Eqv (letpair (Tm.pair a b) r) (let_ a (let_ (b.ren Ren.wk) r)) :=
  proof_letpair_pair a b r

/-- let₂-bind: `let (x, y) = e; r ≈ let z = e; let (x, y) = z; r`. -/
theorem letpair_bind {ε : Eff} (e : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) L) :
    Eqv (letpair e r) (let_ e (letpair (.var (ε := ε) .z) (r.ren Ren.wk.lift.lift))) :=
  proof_letpair_bind e r

/-! ## Case -/

/-- case-inl: `case (ιl a) {ιl x : r, ιr y : s} ≈ let x = a; r`. -/
theorem case_inl {ε : Eff} (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L) :
    Eqv (case (Tm.inl a) r s) (let_ a r) :=
  Cren_congr a _ (LEqv.let_inl_case r.tr s.tr)

/-- case-inr: `case (ιr b) {ιl x : r, ιr y : s} ≈ let y = b; s`. -/
theorem case_inr {ε : Eff} (b : Tm S ε Γ B) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L) :
    Eqv (case (Tm.inr b) r s) (let_ b s) :=
  Cren_congr b _ (LEqv.let_inr_case r.tr s.tr)

/-- case-bind: `case e {ιl x : r, ιr y : s} ≈ let z = e; case z {ιl x : r, ιr y : s}`. -/
theorem case_bind {ε : Eff} (e : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) L)
    (s : Rgn S (B :: Γ) L) :
    Eqv (case e r s)
      (let_ e (case (.var (ε := ε) .z) (r.ren Ren.wk.lift) (s.ren Ren.wk.lift))) :=
  proof_case_bind e r s

/-! ## Where-blocks: β and η -/

/-- cfg-β₁: `br ℓₖ a where W ≈ (let xₖ = a; tₖ) where W`. -/
theorem cfg_beta₁ (x : Var N A) (a : Tm S .pure Γ A) (W : Blocks S Γ L N) :
    Eqv (wh N (br x.appL a) W) (wh N (let_ a (W x)) W) :=
  proof_cfg_beta₁ x a W

/-- cfg-β₂: `br κ b where W ≈ br κ b` for a label `κ` that `W` does not define. -/
theorem cfg_beta₂ (x : Var L A) (b : Tm S .pure Γ A) (W : Blocks S Γ L N) :
    Eqv (wh N (br (Var.appR N x) b) W) (br x b) :=
  wh_dead (br x b) W

/-- cfg-η: `r where W ≈ [cfgs W]r`. -/
theorem cfg_eta (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N r W) (r.lsubst (cfgs W)) :=
  proof_cfg_eta r W

end Rgn

end SSA
