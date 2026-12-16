module

public import Silmaril.SSA.LexEquations.Expression.Thms
public import Silmaril.SSA.Krishnaswami.Lex.RulesFix.Thms
public import Silmaril.SSA.Krishnaswami.Lex.RulesUni.Thms

/-!
# Region derivations for Neel Krishnaswami's lexical SSA

Figures 17–20 of Ghalayini and Krishnaswami, *The Denotational Semantics of SSA*.
Rule signatures adapt Neel Krishnaswami, *ssa-v2*, `lean/SSA/Lex/Rules*.lean`,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LexEquations

open Rgn

variable {S : Sig}

/-- Every expression is iteration-free. Control-flow loops in where-blocks are allowed. -/
def IsPaper : {Γ L : Ctx S} → Rgn S Γ L → Prop
  | _, _, .br _ _ => True
  | _, _, .let_ a r => Fragment.paper.fits (widen a) ∧ IsPaper r
  | _, _, .letpair a r => Fragment.paper.fits (widen a) ∧ IsPaper r
  | _, _, .case a l r => Fragment.paper.fits (widen a) ∧ IsPaper l ∧ IsPaper r
  | _, _, .wh _ r W => IsPaper r ∧ ∀ ⦃A : S.Ty⦄ x, IsPaper (W (A := A) x)

/-- Nonrecursive generators. Codiagonal here has the paper's singleton arity. -/
inductive RegionRule : {Γ L : Ctx S} → Rgn S Γ L → Rgn S Γ L → Prop
  | initial {Γ L : Ctx S}
      (x : Var Γ .zero) (r r' : Rgn S Γ L) : RegionRule r r'
  | let_beta {Γ L : Ctx S} {A : S.Ty}
      (a : Tm S .pure Γ A) (r : Rgn S (A :: Γ) L) : RegionRule (let_ a r) (r.subst₁ a)
  | let_let {Γ L : Ctx S} {A B : S.Ty}
      {ε : Eff} (a : Tm S ε Γ A) (b : Tm S ε (A :: Γ) B) (r : Rgn S (B :: Γ) L) :
      RegionRule (let_ (Tm.let_ a b) r) (let_ a (let_ b (r.ren Ren.wk.lift)))
  | let_op {Γ L : Ctx S}
      (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) (r : Rgn S (S.etrg f :: Γ) L) :
      RegionRule (let_ (.eop f a) r) (let_ a (let_ (.eop f (.var .z)) (r.ren Ren.wk.lift)))
  | let_pop {Γ L : Ctx S}
      {ε : Eff} (p : S.POp) (a : Tm S ε Γ (S.psrc p)) (r : Rgn S (S.ptrg p :: Γ) L) :
      RegionRule (let_ (.pop p a) r) (let_ a (let_ (.pop (ε := ε) p (.var .z)) (r.ren Ren.wk.lift)))
  | let_abort {Γ L : Ctx S} {A : S.Ty}
      {ε : Eff} (a : Tm S ε Γ .zero) (r : Rgn S (A :: Γ) L) :
      RegionRule (let_ (.abort a) r) (let_ a (let_ (.abort (ε := ε) (.var .z)) (r.ren Ren.wk.lift)))
  | let_letpair {Γ L : Ctx S} {A B C : S.Ty}
      {ε : Eff} (e : Tm S ε Γ (.prod A B)) (c : Tm S ε (B :: A :: Γ) C)
      (r : Rgn S (C :: Γ) L) :
      RegionRule (let_ (Tm.letpair e c) r) (letpair e (let_ c (r.ren (Ren.wk.comp Ren.wk).lift)))
  | let_case {Γ L : Ctx S} {A B C : S.Ty}
      {ε : Eff} (e : Tm S ε Γ (.sum A B)) (a : Tm S ε (A :: Γ) C)
      (b : Tm S ε (B :: Γ) C) (r : Rgn S (C :: Γ) L) :
      RegionRule (let_ (Tm.case e a b) r)
        (case e (let_ a (r.ren Ren.wk.lift)) (let_ b (r.ren Ren.wk.lift)))
  | letpair_pair {Γ L : Ctx S} {A B : S.Ty}
      {ε : Eff} (a : Tm S ε Γ A) (b : Tm S ε Γ B) (r : Rgn S (B :: A :: Γ) L) :
      RegionRule (letpair (Tm.pair a b) r) (let_ a (let_ (b.ren Ren.wk) r))
  | letpair_bind {Γ L : Ctx S} {A B : S.Ty}
      {ε : Eff} (e : Tm S ε Γ (.prod A B)) (r : Rgn S (B :: A :: Γ) L) :
      RegionRule (letpair e r) (let_ e (letpair (.var (ε := ε) .z) (r.ren Ren.wk.lift.lift)))
  | case_inl {Γ L : Ctx S} {A B : S.Ty}
      {ε : Eff} (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L) :
      RegionRule (case (Tm.inl a) r s) (let_ a r)
  | case_inr {Γ L : Ctx S} {A B : S.Ty}
      {ε : Eff} (b : Tm S ε Γ B) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L) :
      RegionRule (case (Tm.inr b) r s) (let_ b s)
  | case_bind {Γ L : Ctx S} {A B : S.Ty}
      {ε : Eff} (e : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) L)
      (s : Rgn S (B :: Γ) L) :
      RegionRule (case e r s)
        (let_ e (case (.var (ε := ε) .z) (r.ren Ren.wk.lift) (s.ren Ren.wk.lift)))
  | cfg_beta₁ {Γ L N : Ctx S} {A : S.Ty}
      (x : Var N A) (a : Tm S .pure Γ A) (W : Blocks S Γ L N) :
      RegionRule (wh N (br x.appL a) W) (wh N (let_ a (W x)) W)
  | cfg_beta₂ {Γ L N : Ctx S} {A : S.Ty}
      (x : Var L A) (b : Tm S .pure Γ A) (W : Blocks S Γ L N) :
      RegionRule (wh N (br (Var.appR N x) b) W) (br x b)
  | cfg_eta {Γ L N : Ctx S}
      (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
      RegionRule (wh N r W) (r.lsubst (cfgs W))
  | codiag {Γ L : Ctx S} {A : S.Ty}
      (r : Rgn S Γ ([A] ++ L))
      (s : ∀ ⦃B : S.Ty⦄, Var [A] B → Rgn S (B :: Γ) ([A] ++ ([A] ++ L))) :
      RegionRule (wh [A] r fun _ x => wh [A] (br x.appL (.var .z)) fun _ y => (s y).ren Ren.wk.lift)
        (wh [A] r fun _ y => (s y).lren (Ren.contr [A]))
  | dinat {Γ L N M : Ctx S}
      (r : Rgn S Γ (N ++ L)) (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L))
      (t : ∀ ⦃B : S.Ty⦄, Var M B → Rgn S (B :: Γ) (N ++ L)) :
      RegionRule (wh M (r.lsubst (LSubst.ext M σ)) fun _ y => (t y).lsubst (LSubst.ext M σ).wk)
        (wh N r fun _ x => (σ x).lsubst (LSubst.ext N t).wk)

/-- Independent paper derivations. The common bound of expression premises is
the upper effect. A pure-bound proof can enter via `ExprEq.weaken`.
No inherited region equation is a premise, including in uniformity. -/
inductive RegionEq : {Γ L : Ctx S} → Rgn S Γ L → Rgn S Γ L → Prop
  | step {Γ L : Ctx S} {r s : Rgn S Γ L} :
      RegionRule r s → IsPaper r → IsPaper s → RegionEq r s
  | refl {Γ L : Ctx S} (r : Rgn S Γ L) : IsPaper r → RegionEq r r
  | symm {Γ L : Ctx S} {r s : Rgn S Γ L} : RegionEq r s → RegionEq s r
  | trans {Γ L : Ctx S} {r s t : Rgn S Γ L} : RegionEq r s → RegionEq s t → RegionEq r t
  | let_congr {Γ L : Ctx S} {A : S.Ty} {ε δ : Eff} {a : Tm S ε Γ A} {b : Tm S δ Γ A}
      {r s : Rgn S (A :: Γ) L} :
      ExprEq .paper (widen a) (widen b) → RegionEq r s → RegionEq (let_ a r) (let_ b s)
  | letpair_congr {Γ L : Ctx S} {A B : S.Ty} {ε δ : Eff}
      {a : Tm S ε Γ (.prod A B)} {b : Tm S δ Γ (.prod A B)} {r s : Rgn S (B :: A :: Γ) L} :
      ExprEq .paper (widen a) (widen b) → RegionEq r s → RegionEq (letpair a r) (letpair b s)
  | case_congr {Γ L : Ctx S} {A B : S.Ty} {ε δ : Eff}
      {a : Tm S ε Γ (.sum A B)} {b : Tm S δ Γ (.sum A B)}
      {l l' : Rgn S (A :: Γ) L} {r r' : Rgn S (B :: Γ) L} :
      ExprEq .paper (widen a) (widen b) → RegionEq l l' → RegionEq r r' →
      RegionEq (case a l r) (case b l' r')
  | wh_congr {Γ L N : Ctx S} {r s : Rgn S Γ (N ++ L)} {W V : Blocks S Γ L N} :
      RegionEq r s → (∀ ⦃A : S.Ty⦄ (x : Var N A), RegionEq (W x) (V x)) →
      RegionEq (wh N r W) (wh N s V)
  | uni {Γ L : Ctx S} {A B : S.Ty} (e : Tm S .pure (A :: Γ) B) (s : Rgn S (B :: Γ) (B :: L))
      (t : Rgn S (A :: Γ) (A :: L)) (r : Rgn S Γ (A :: L)) :
      IsPaper r → IsPaper s → IsPaper t →
      RegionEq (let_ e (s.ren Ren.wk.lift))
        (wh [A] (t.lren Ren.wk.lift) (Blocks.one (br (.s .z) (e.ren Ren.wk.lift)))) →
      RegionEq (wh [B] (wh [A] (r.lren Ren.wk.lift) (Blocks.one (br (.s .z) e))) (Blocks.one s))
        (wh [A] r (Blocks.one t))

end SSA.LexEquations
