module

public import Silmaril.SSA.Krishnaswami.Lex.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Lex.WhereLaws.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equations of [SSA] hold for the inherited equality (ssa.md §2.7, (E3))

The rules of [SSA] Figures 17–20 for regions, for `Rgn.Eqv`.  Congruence in the subregions is
`Rgn.Eqv.let_congr`, …, `Rgn.Eqv.wh_congr`.  This file has congruence in the expression, the
rule for an initial context, and the rules for lets, cases and the β and η rules of
where-blocks; `SSA.Lex.RulesFix` has codiag, uni and dinat.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ : Ctx S} {L N : Ctx S} {A B C : S.Ty}

/-! ## Congruence in the expression, and the initial rule -/

namespace Eqv

theorem let_congr_tm {a a' : Tm S .imp Γ A} (h : SSA.Eqv a a') (r : Rgn S (A :: Γ) L) :
    Eqv (let_ a r) (let_ a' r) :=
  C_eqv h _

theorem letpair_congr_tm {e e' : Tm S .imp Γ (.prod A B)} (h : SSA.Eqv e e')
    (r : Rgn S (B :: A :: Γ) L) : Eqv (letpair e r) (letpair e' r) :=
  C_eqv h _

theorem case_congr_tm {e e' : Tm S .imp Γ (.sum A B)} (h : SSA.Eqv e e')
    (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L) : Eqv (case e r s) (case e' r s) :=
  C_eqv h _

end Eqv

/-- initial: a variable of type `0` in `Γ` equates all regions. -/
theorem initial (x : Var Γ .zero) (r r' : Rgn S Γ L) : Eqv r r' := by
  have h : ∀ q : Rgn S Γ L, LEqv (LTm.abort (.var x)) q.tr := fun q => by
    simpa only [LTm.subst₁_wk] using LEqv.zero_eta (.var x) q.tr.wk
  exact (h r).symm.trans (h r')

/-! ## Unary let -/

/-- let₁-β: `let x = a; r ≈ [a/x]r` for pure `a`. -/
theorem let_beta (a : Tm S .pure Γ A) (r : Rgn S (A :: Γ) L) : Eqv (let_ a r) (r.subst₁ a) :=
  (C_pure a r.tr).trans (tr_subst₁ r a).symm

/-- let₁-let₁: `let y = (let x = a; b); r ≈ let x = a; let y = b; r`. -/
theorem let_let {ε : Eff} (a : Tm S ε Γ A) (b : Tm S ε (A :: Γ) B) (r : Rgn S (B :: Γ) L) :
    Eqv (let_ (Tm.let_ a b) r) (let_ a (let_ b (r.ren Ren.wk.lift))) :=
  LEqv.of_eq (by simp only [tr, Tm.C, Tm.Cren, tr_ren, LTm.wk₁, Ren.lift_id])

/-- let₁-op: `let y = f a; r ≈ let x = a; let y = f x; r`. -/
theorem let_op (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) (r : Rgn S (S.etrg f :: Γ) L) :
    Eqv (let_ (.eop f a) r) (let_ a (let_ (.eop f (.var .z)) (r.ren Ren.wk.lift))) :=
  Eqv.trans (r' := let_ (Tm.let_ a (.eop f (.var .z))) r)
    (LEqv.of_eq (Cren_eop_bind f a (Ren.id Γ) r.tr)) (let_let _ _ _)

/-- let₁-op for an instruction without effect. -/
theorem let_pop (p : S.POp) (a : Tm S .imp Γ (S.psrc p)) (r : Rgn S (S.ptrg p :: Γ) L) :
    Eqv (let_ (.pop p a) r) (let_ a (let_ (.pop (ε := .imp) p (.var .z)) (r.ren Ren.wk.lift))) :=
  Eqv.trans (r' := let_ (Tm.let_ a (.pop p (.var .z))) r)
    (LEqv.of_eq (Cren_pop_bind p a (Ren.id Γ) r.tr)) (let_let _ _ _)

/-- let₁-abort: `let y = abort a; r ≈ let x = a; let y = abort x; r`. -/
theorem let_abort (a : Tm S .imp Γ .zero) (r : Rgn S (A :: Γ) L) :
    Eqv (let_ (.abort a) r) (let_ a (let_ (.abort (ε := .imp) (.var .z)) (r.ren Ren.wk.lift))) :=
  Eqv.trans (r' := let_ (Tm.let_ a (.abort (.var .z))) r)
    (LEqv.of_eq (Cren_abort_bind a (Ren.id Γ) r.tr)) (let_let _ _ _)

/-- let₁-let₂: `let z = (let (x, y) = e; c); r ≈ let (x, y) = e; let z = c; r`. -/
theorem let_letpair {ε : Eff} (e : Tm S ε Γ (.prod A B)) (c : Tm S ε (B :: A :: Γ) C)
    (r : Rgn S (C :: Γ) L) :
    Eqv (let_ (Tm.letpair e c) r) (letpair e (let_ c (r.ren (Ren.wk.comp Ren.wk).lift))) :=
  LEqv.of_eq (by
    simp only [tr, Tm.C, Tm.Cren, tr_ren, ren_Cren, LTm.ren_ren, ← Ren.lift_comp]
    rfl)

/-- let₁-case: `let z = case e {ιl x : a, ιr y : b}; r ≈ case e {ιl x : let z = a; r, ιr y : let z = b; r}`. -/
theorem let_case {ε : Eff} (e : Tm S ε Γ (.sum A B)) (a : Tm S ε (A :: Γ) C)
    (b : Tm S ε (B :: Γ) C) (r : Rgn S (C :: Γ) L) :
    Eqv (let_ (Tm.case e a b) r)
      (case e (let_ a (r.ren Ren.wk.lift)) (let_ b (r.ren Ren.wk.lift))) :=
  LEqv.trans (Cren_case' e a b (Ren.id Γ) r.tr)
    (.of_eq (by simp only [tr, Tm.C, tr_ren, LTm.wk₁, Ren.lift_id]))

/-- `cfgs W` sends each label `κ` of `L, N` to `br κ x where W`. -/
def cfgs (W : Blocks S Γ L N) : LSubst S Γ (N ++ L) L :=
  fun _ κ => wh N (br κ (.var .z)) fun _ x => (W x).ren Ren.wk.lift

end Rgn

end SSA
