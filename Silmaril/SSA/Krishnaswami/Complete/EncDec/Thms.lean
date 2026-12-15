module

public import Silmaril.SSA.Krishnaswami.Complete.EncDec.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.EncDec

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/EncDec.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

/-- `dec (enc x) ≈ x`.  At products: pair-β and η for pure pairs.  At sums: the commuting
conversion `Eqv.case_case`, case-β and case-η. -/
theorem dec_enc : (A : S.Ty) → PEqv ((dec A).inst (enc A)) (.var .z) :=
  proof_dec_enc

/-- `enc (dec x) ≈ x`.  As `dec_enc`. -/
theorem enc_dec : (A : S.Ty) → PEqv ((enc A).inst (dec A)) (.var .z) :=
  proof_enc_dec

/-- `dec (enc v) ≈ v` for a pure term `v`. -/
theorem dec_enc_inst {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    PEqv ((dec A).inst ((enc A).inst v)) v :=
  proof_dec_enc_inst v

/-- `enc (dec v) ≈ v` for a pure term `v`. -/
theorem enc_dec_inst {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ (ty A)) :
    PEqv ((enc A).inst ((dec A).inst v)) v := by
  have h := PEqv.inst_congr (enc_dec A) (.refl v)
  simpa only [tmnorm] using h

/-- `dec (enc x) ≈ x` at a variable, as an equation between terms at effect `⊤`. -/
theorem dec_enc_var {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    Eqv (((dec A).inst ((enc A).inst (.var x))).up : Tm S .imp Γ A) (.var x) := by
  simpa only [PEqv, Tm.up] using dec_enc_inst (.var x)

/-- `enc` of a pair is the pair of the `enc`s.  Uses pair-β. -/
theorem enc_pair {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    PEqv ((enc (.prod A B)).inst (.pair v w)) (.pair ((enc A).inst v) ((enc B).inst w)) := by
  simp only [PEqv, enc, tmnorm]
  tm_beta
  exact .refl _

/-- `enc` of a left injection.  Uses case-β and let-β. -/
theorem enc_inl {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ A) :
    PEqv ((enc (.sum A B)).inst (.inl v)) (.inl ((enc A).inst v)) := by
  have h := Eqv.case_beta_l_pure (B := B) v (.inl (B := ty B) ((enc A).inst (.var .z)).up)
    (.inr ((enc B).inst (.var .z)).up)
  simpa only [PEqv, enc, tmnorm] using h

/-- `enc` of a right injection.  Uses case-β and let-β. -/
theorem enc_inr {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ B) :
    PEqv ((enc (.sum A B)).inst (.inr v)) (.inr ((enc B).inst v)) := by
  have h := Eqv.case_beta_r_pure (A := A) v (.inl (B := ty B) ((enc A).inst (.var .z)).up)
    (.inr ((enc B).inst (.var .z)).up)
  simpa only [PEqv, enc, tmnorm] using h

@[tmnorm] theorem proj_z {Γ : Ctx S} {A : S.Ty} :
    proj (Var.z : Var (A :: Γ) A) = pr₂ (.var .z) :=
  proof_proj_z

@[tmnorm] theorem proj_s {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) :
    proj (Var.s (B := B) x) = (proj x).inst (pr₁ (.var .z)) :=
  proof_proj_s x

/-- A variable denotes the class of its projection. -/
theorem interp_var {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : (interp S).var x = mk (proj x) := by
  induction x with
  | z => rfl
  | s x ih => rw [Interp.var_s, ih, fst_eq, mk_comp_mk]; rfl

@[tmnorm] theorem unpackAt_apply {Γ Γ' : Ctx S} {A : S.Ty} (d : Tm S .pure Γ' (ctx Γ))
    (x : Var Γ A) : unpackAt d x = (dec A).inst ((proj x).inst d) :=
  proof_unpackAt_apply d x

theorem unpackAt_comp {Γ Γ' Γ'' : Ctx S} (d : Tm S .pure Γ' (ctx Γ)) (σ : Subst Γ' Γ'') :
    (unpackAt d).comp σ = unpackAt (d.subst σ) :=
  proof_unpackAt_comp d σ

theorem unpackAt_renR {Γ Γ' Γ'' : Ctx S} (d : Tm S .pure Γ' (ctx Γ)) (ρ : Ren Γ' Γ'') :
    Subst.renR (unpackAt d) ρ = unpackAt (d.ren ρ) :=
  proof_unpackAt_renR d ρ

/-- Unpacking from provably equal values. -/
theorem unpackAt_congr {Γ Γ' : Ctx S} {d d' : Tm S .pure Γ' (ctx Γ)} (h : PEqv d d') :
    SubstEqv (unpackAt d) (unpackAt d') :=
  proof_unpackAt_congr h

/-- Unpacking an extended context from a pair: pair-β. -/
theorem unpackAt_pair {Γ Γ' : Ctx S} {A : S.Ty} (d : Tm S .pure Γ' (ctx Γ))
    (w : Tm S .pure Γ' (ty A)) :
    SubstEqv (unpackAt (Γ := A :: Γ) (.pair d w)) ((unpackAt d).cons ((dec A).inst w)) :=
  proof_unpackAt_pair d w

/-- Unpacking an extended context from a pair whose second component is encoded. -/
theorem unpackAt_pair_enc {Γ Γ' : Ctx S} {A : S.Ty} (d : Tm S .pure Γ' (ctx Γ))
    (v : Tm S .pure Γ' A) :
    SubstEqv (unpackAt (Γ := A :: Γ) (.pair d ((enc A).inst v))) ((unpackAt d).cons v) :=
  proof_unpackAt_pair_enc d v

/-- Unpacking the tuple of the variables gives the variables back. -/
theorem unpackAt_pack : (Γ : Ctx S) → SubstEqv (unpackAt (pack Γ)) (Subst.id Γ) :=
  proof_unpackAt_pack

@[tmnorm] theorem den_subst {Γ Γ' Γ'' : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A)
    (d : Tm S .pure Γ' (ctx Γ)) (σ : Subst Γ' Γ'') : (den a d).subst σ = den a (d.subst σ) :=
  proof_den_subst a d σ

@[tmnorm] theorem den_ren {Γ Γ' Γ'' : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A)
    (d : Tm S .pure Γ' (ctx Γ)) (ρ : Ren Γ' Γ'') : (den a d).ren ρ = den a (d.ren ρ) :=
  proof_den_ren a d ρ

@[tmnorm] theorem den_inst {Γ Γ' : Ctx S} {A X : S.Ty} (a : Tm S .imp Γ A)
    (d : Tm S .pure [X] (ctx Γ)) (v : Tm S .pure Γ' X) : (den a d).inst v = den a (d.inst v) :=
  proof_den_inst a d v

theorem den_congr {Γ Γ' : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a')
    {d d' : Tm S .pure Γ' (ctx Γ)} (hd : PEqv d d') : Eqv (den a d) (den a' d') :=
  proof_den_congr h hd

/-- The denotation of a term in an extended context, at a pair whose second component is
encoded. -/
theorem den_pair_enc {Γ Γ' : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) B)
    (d : Tm S .pure Γ' (ctx Γ)) (v : Tm S .pure Γ' A) :
    Eqv (den b (.pair d ((enc A).inst v))) ((enc B).app (b.subst ((unpackAt d).cons v))) :=
  Eqv.app_congr _ (Eqv.subst_congr_right b (unpackAt_pair_enc d v))

theorem den_congr_right {Γ Γ' : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A)
    {d d' : Tm S .pure Γ' (ctx Γ)} (hd : PEqv d d') : Eqv (den a d) (den a d') :=
  den_congr (.refl a) hd

/-- `let y = den a d; c ≈ let x = a[unpackAt d]; c[enc x/y]`.  Uses let-assoc and let-β. -/
theorem let_den {Γ Γ' : Ctx S} {A C : S.Ty} (a : Tm S .imp Γ A) (d : Tm S .pure Γ' (ctx Γ))
    (c : Tm S .imp (ty A :: Γ') C) :
    Eqv (let_ (den a d) c)
      (let_ (a.subst (unpackAt d)) (c.substTop ((enc A).inst (.var .z)))) :=
  Eqv.let_app _ _ c

/-- The denotation of a term of the form `let x = a; t'`, in particular of `E[a]` by its binding
rule.  Uses let-assoc. -/
theorem den_bind {Γ Γ' : Ctx S} {A B : S.Ty} {t : Tm S .imp Γ B} {a : Tm S .imp Γ A}
    {t' : Tm S .imp (A :: Γ) B} (h : Eqv t (let_ a t')) (d : Tm S .pure Γ' (ctx Γ)) :
    Eqv (den t d)
      (let_ (a.subst (unpackAt d))
        ((enc B).app (t'.subst ((unpackAt d.wk).cons (.var .z))))) :=
  proof_den_bind h d

/-- The step shared by the clauses of the key lemma for the term formers with a subterm in
evaluation position: if `t ≈ let x = a; t'` (a binding rule) and the continuation `c` of the
denotation agrees with `t'` once its argument is encoded, then `let y = ⟦a⟧; c` is `⟦t⟧`. -/
theorem den_step {Γ : Ctx S} {A B : S.Ty} {t : Tm S .imp Γ B} {a : Tm S .imp Γ A}
    {t' : Tm S .imp (A :: Γ) B} (h : Eqv t (let_ a t')) (c : Tm S .imp [ty A, ctx Γ] (ty B))
    (hc : Eqv (c.substTop ((enc A).inst (.var .z)))
      ((enc B).app (t'.subst ((unpackAt (.var (.s .z))).cons (.var .z))))) :
    Eqv (let_ (den a (.var .z)) c) (den t (.var .z)) :=
  (let_den a _ c).trans ((Eqv.let_congr (.refl _) hc).trans (den_bind h _).symm)

end Syn

/-! `tm_norm` (hence `tm_beta`) also contracts projections inside `Tm.app` and `Syn.den`. -/

macro_rules
  | `(tactic| tm_norm) => `(tactic| (apply Eqv.app_congr; tm_norm))

macro_rules
  | `(tactic| tm_norm) => `(tactic| (apply Syn.den_congr_right; tm_norm))

end SSA
