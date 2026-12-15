module

public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Eqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the equational theory (notes §2.4)

`VEq U v v'` and `CEq U t t'` are the sets of derivations of `Γ ⊢ v = v' : A` and
`Γ | Δ ⊢ t = t' : P`.  Both are indexed by typed terms, so an equation relates two derivations
of the same judgement.

The two uniformity rules have a side condition on the map `h`.  The theory is parametrized by
that condition, `U : Side S`.  The theory of the notes is `Side.pure`: `h` is a pure term.
Soundness in a model (proofs 8.7) is proved for every side condition that the model validates.
-/

@[expose] public section

namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Pure terms -/

mutual
/-- A value is pure when it contains no instruction `f(…)`, no iter or fix, and no application
`v[−]` (notes §2.4). -/
def Val.isPure {Γ : Ctx S} {A : VTy S.Base} : Val S Γ A → Bool
  | .var _ => true
  | .unit => true
  | .pair v w => v.isPure && w.isPure
  | .pop _ v => v.isPure
  | .inl v => v.isPure
  | .inr v => v.isPure
  | .llam t => t.isPure
  | .let_ v w => v.isPure && w.isPure
  | .letpair v w => v.isPure && w.isPure
  | .case v w w' => v.isPure && w.isPure && w'.isPure
  | .abort v => v.isPure
/-- A computation is pure when it contains no instruction `f(…)`, no iter or fix, and no
application `v[−]` (notes §2.4). -/
def Cmp.isPure {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} : Cmp S Γ Δ P → Bool
  | .let_ v t => v.isPure && t.isPure
  | .letpair v t => v.isPure && t.isPure
  | .case v t u => v.isPure && t.isPure && u.isPure
  | .abort v => v.isPure
  | .stoup => true
  | .lapp _ _ => false
  | .slet t u => t.isPure && u.isPure
  | .star => true
  | .letstar t u => t.isPure && u.isPure
  | .tens v t => v.isPure && t.isPure
  | .lettens t u => t.isPure && u.isPure
  | .lam t => t.isPure
  | .app t v => t.isPure && v.isPure
  | .pair t u => t.isPure && u.isPure
  | .fst t => t.isPure
  | .snd t => t.isPure
  | .top => true
  | .inl t => t.isPure
  | .inr t => t.isPure
  | .match_ t u u' => t.isPure && u.isPure && u'.isPure
  | .absurd t => t.isPure
  | .opd _ _ => false
  | .opl _ _ _ => false
  | .iter _ _ => false
  | .fix _ _ => false
end

/-- A side condition for the two uniformity rules: which maps `h` they may be used with. -/
structure Side (S : Sig) where
  /-- maps between returner types allowed in iter-unif -/
  ret : ∀ {Γ : Ctx S} {S₁ S₁' : RTy S.Base}, Cmp S Γ (some S₁.toC) S₁'.toC → Prop
  /-- maps between label types allowed in fix-unif -/
  lab : ∀ {Γ : Ctx S} {M' M : LTy S.Base}, Cmp S Γ (some M'.toC) M.toC → Prop

/-- The side condition of the notes: `h` is pure. -/
def Side.pure : Side S where
  ret h := h.isPure = true
  lab h := h.isPure = true

/-- The empty side condition: the theory without the two uniformity rules. -/
def Side.none : Side S where
  ret _ := False
  lab _ := False

/-! ## The equations -/

mutual
/-- `Γ ⊢ v = v' : A`. -/
inductive VEq (U : Side S) : {Γ : Ctx S} → {A : VTy S.Base} → Val S Γ A → Val S Γ A → Prop
  | refl {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A) : VEq U v v
  | symm {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A} : VEq U v v' → VEq U v' v
  | trans {Γ : Ctx S} {A : VTy S.Base} {v v' v'' : Val S Γ A} :
      VEq U v v' → VEq U v' v'' → VEq U v v''
  -- congruence
  | pair_congr {Γ : Ctx S} {A B : VTy S.Base} {v v' : Val S Γ A} {w w' : Val S Γ B} :
      VEq U v v' → VEq U w w' → VEq U (.pair v w) (.pair v' w')
  | pop_congr {Γ : Ctx S} (p : S.POp) {v v' : Val S Γ (ofTy (S.psrc p))} :
      VEq U v v' → VEq U (.pop p v) (.pop p v')
  | inl_congr {Γ : Ctx S} {A B : VTy S.Base} {v v' : Val S Γ A} :
      VEq U v v' → VEq U (.inl (B := B) v) (.inl v')
  | inr_congr {Γ : Ctx S} {A B : VTy S.Base} {v v' : Val S Γ B} :
      VEq U v v' → VEq U (.inr (A := A) v) (.inr v')
  | llam_congr {Γ : Ctx S} {P Q : CTy S.Base} {t t' : Cmp S Γ (some P) Q} :
      CEq U t t' → VEq U (.llam t) (.llam t')
  | let_congr {Γ : Ctx S} {A C : VTy S.Base} {v v' : Val S Γ A} {w w' : Val S (A :: Γ) C} :
      VEq U v v' → VEq U w w' → VEq U (.let_ v w) (.let_ v' w')
  | letpair_congr {Γ : Ctx S} {A B C : VTy S.Base} {v v' : Val S Γ (.prod A B)}
      {w w' : Val S (B :: A :: Γ) C} :
      VEq U v v' → VEq U w w' → VEq U (.letpair v w) (.letpair v' w')
  | case_congr {Γ : Ctx S} {A B C : VTy S.Base} {v v' : Val S Γ (.sum A B)}
      {w₁ w₁' : Val S (A :: Γ) C} {w₂ w₂' : Val S (B :: Γ) C} :
      VEq U v v' → VEq U w₁ w₁' → VEq U w₂ w₂' → VEq U (.case v w₁ w₂) (.case v' w₁' w₂')
  | abort_congr {Γ : Ctx S} {C : VTy S.Base} {v v' : Val S Γ .zero} :
      VEq U v v' → VEq U (.abort (C := C) v) (.abort v')
  -- ⊸
  /-- `λ°z. v[z] = v` -/
  | lolli_eta {Γ : Ctx S} {P Q : CTy S.Base} (v : Val S Γ (.lolli P Q)) :
      VEq U (.llam (.lapp v .stoup)) v
  -- data
  /-- `let (x, y) = (v, w); e = e[v/x, w/y]` -/
  | pair_beta {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S Γ A) (w : Val S Γ B)
      (e : Val S (B :: A :: Γ) C) :
      VEq U (.letpair (.pair v w) e) (e.subst₂ v w)
  /-- `let (x, y) = v; e[(x, y)/w] = e[v/w]` -/
  | pair_eta {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S Γ (.prod A B))
      (e : Val S (.prod A B :: Γ) C) :
      VEq U (.letpair v (e.subst Subst.pair)) (e.subst₁ v)
  | case_beta_l {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S Γ A) (e : Val S (A :: Γ) C)
      (e' : Val S (B :: Γ) C) :
      VEq U (.case (.inl v) e e') (e.subst₁ v)
  | case_beta_r {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S Γ B) (e : Val S (A :: Γ) C)
      (e' : Val S (B :: Γ) C) :
      VEq U (.case (.inr v) e e') (e'.subst₁ v)
  /-- `case v {ιl x. e[ιl x/w]; ιr y. e[ιr y/w]} = e[v/w]` -/
  | case_eta {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S Γ (.sum A B))
      (e : Val S (.sum A B :: Γ) C) :
      VEq U (.case v (e.substTop (.inl (.var .z))) (e.substTop (.inr (.var .z)))) (e.subst₁ v)
  /-- `abort v = e[v/w]` -/
  | zero_eta {Γ : Ctx S} {C : VTy S.Base} (v : Val S Γ .zero) (e : Val S (.zero :: Γ) C) :
      VEq U (.abort v) (e.subst₁ v)
  /-- `v = ()` at type `1` -/
  | unit_eta {Γ : Ctx S} (v : Val S Γ .unit) : VEq U v .unit
  /-- `let x = v; e = e[v/x]` -/
  | let_beta {Γ : Ctx S} {A C : VTy S.Base} (v : Val S Γ A) (e : Val S (A :: Γ) C) :
      VEq U (.let_ v e) (e.subst₁ v)
/-- `Γ | Δ ⊢ t = t' : P`. -/
inductive CEq (U : Side S) :
    {Γ : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → Cmp S Γ Δ P → Cmp S Γ Δ P → Prop
  | refl {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P) : CEq U t t
  | symm {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P} :
      CEq U t t' → CEq U t' t
  | trans {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' t'' : Cmp S Γ Δ P} :
      CEq U t t' → CEq U t' t'' → CEq U t t''
  -- congruence
  | let_congr {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} {v v' : Val S Γ A}
      {t t' : Cmp S (A :: Γ) Δ P} :
      VEq U v v' → CEq U t t' → CEq U (.let_ v t) (.let_ v' t')
  | letpair_congr {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
      {v v' : Val S Γ (.prod A B)} {t t' : Cmp S (B :: A :: Γ) Δ P} :
      VEq U v v' → CEq U t t' → CEq U (.letpair v t) (.letpair v' t')
  | case_congr {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
      {v v' : Val S Γ (.sum A B)} {t₁ t₁' : Cmp S (A :: Γ) Δ P} {t₂ t₂' : Cmp S (B :: Γ) Δ P} :
      VEq U v v' → CEq U t₁ t₁' → CEq U t₂ t₂' → CEq U (.case v t₁ t₂) (.case v' t₁' t₂')
  | abort_congr {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {v v' : Val S Γ .zero} :
      VEq U v v' → CEq U (.abort (Δ := Δ) (P := P) v) (.abort v')
  | lapp_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {v v' : Val S Γ (.lolli P Q)}
      {t t' : Cmp S Γ Δ P} :
      VEq U v v' → CEq U t t' → CEq U (.lapp v t) (.lapp v' t')
  | slet_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {t t' : Cmp S Γ Δ P}
      {u u' : Cmp S Γ (some P) Q} :
      CEq U t t' → CEq U u u' → CEq U (.slet t u) (.slet t' u')
  | letstar_congr {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ .one}
      {u u' : Cmp S Γ none P} :
      CEq U t t' → CEq U u u' → CEq U (.letstar t u) (.letstar t' u')
  | tens_congr {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} {v v' : Val S Γ A}
      {t t' : Cmp S Γ Δ P} :
      VEq U v v' → CEq U t t' → CEq U (.tens v t) (.tens v' t')
  | lettens_congr {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
      {t t' : Cmp S Γ Δ (.tensor A P)} {u u' : Cmp S (A :: Γ) (some P) Q} :
      CEq U t t' → CEq U u u' → CEq U (.lettens t u) (.lettens t' u')
  | lam_congr {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
      {t t' : Cmp S (A :: Γ) Δ P} :
      CEq U t t' → CEq U (.lam t) (.lam t')
  | app_congr {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
      {t t' : Cmp S Γ Δ (.arr A P)} {v v' : Val S Γ A} :
      CEq U t t' → VEq U v v' → CEq U (.app t v) (.app t' v')
  | pair_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {t t' : Cmp S Γ Δ P}
      {u u' : Cmp S Γ Δ Q} :
      CEq U t t' → CEq U u u' → CEq U (.pair t u) (.pair t' u')
  | fst_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {t t' : Cmp S Γ Δ (.with_ P Q)} :
      CEq U t t' → CEq U (.fst t) (.fst t')
  | snd_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {t t' : Cmp S Γ Δ (.with_ P Q)} :
      CEq U t t' → CEq U (.snd t) (.snd t')
  | inl_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {t t' : Cmp S Γ Δ P} :
      CEq U t t' → CEq U (.inl (Q := Q) t) (.inl t')
  | inr_congr {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} {t t' : Cmp S Γ Δ Q} :
      CEq U t t' → CEq U (.inr (P := P) t) (.inr t')
  | match_congr {Γ : Ctx S} {Δ : Stoup S} {P Q Q' : CTy S.Base} {t t' : Cmp S Γ Δ (.oplus P Q)}
      {u₁ u₁' : Cmp S Γ (some P) Q'} {u₂ u₂' : Cmp S Γ (some Q) Q'} :
      CEq U t t' → CEq U u₁ u₁' → CEq U u₂ u₂' → CEq U (.match_ t u₁ u₂) (.match_ t' u₁' u₂')
  | absurd_congr {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ .empty} :
      CEq U t t' → CEq U (.absurd (P := P) t) (.absurd t')
  | opd_congr {Γ : Ctx S} (f : S.EOp) {v v' : Val S Γ (ofTy (S.esrc f))} :
      VEq U v v' → CEq U (.opd f v) (.opd f v')
  | opl_congr {Γ : Ctx S} {Δ : Stoup S} (f : S.EOp) {v v' : Val S Γ (ofTy (S.esrc f))}
      {t t' : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)} :
      VEq U v v' → CEq U t t' → CEq U (.opl f v t) (.opl f v' t')
  | iter_congr {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} {s s' : Cmp S Γ Δ S₁.toC}
      {t t' : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)} :
      CEq U s s' → CEq U t t' → CEq U (.iter s t) (.iter s' t')
  | fix_congr {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} {s s' : Cmp S Γ Δ L.toC}
      {t t' : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC} :
      CEq U s s' → CEq U t t' → CEq U (.fix s t) (.fix s' t')
  -- ⊸
  /-- `(λ°z. t)[u] = t[u/z]` -/
  | lolli_beta {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (t : Cmp S Γ (some P) Q)
      (u : Cmp S Γ Δ P) :
      CEq U (.lapp (.llam t) u) (t.ssubst u)
  -- I
  /-- `let ∗ = ∗; u = u` -/
  | one_beta {Γ : Ctx S} {P : CTy S.Base} (u : Cmp S Γ none P) : CEq U (.letstar .star u) u
  /-- `let ∗ = t; u[∗/z] = u[t/z]` -/
  | one_eta {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ .one)
      (u : Cmp S Γ (some .one) P) :
      CEq U (.letstar t (u.ssubst .star)) (u.ssubst t)
  -- F ⊗
  /-- `let F x ⊗ z = F v ⊗ t; u = u[v/x, t/z]` -/
  | tens_beta {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base} (v : Val S Γ A)
      (t : Cmp S Γ Δ P) (u : Cmp S (A :: Γ) (some P) Q) :
      CEq U (.lettens (.tens v t) u) ((u.subst₁ v).ssubst t)
  /-- `let F x ⊗ z = t; u[F x ⊗ z/w] = u[t/w]` -/
  | tens_eta {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
      (t : Cmp S Γ Δ (.tensor A P)) (u : Cmp S Γ (some (.tensor A P)) Q) :
      CEq U (.lettens t (u.wk.ssubst (.tens (.var .z) .stoup))) (u.ssubst t)
  -- ⇒
  /-- `(λx. t)(v) = t[v/x]` -/
  | arr_beta {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
      (t : Cmp S (A :: Γ) Δ P) (v : Val S Γ A) :
      CEq U (.app (.lam t) v) (t.subst₁ v)
  /-- `λx. t(x) = t` -/
  | arr_eta {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
      (t : Cmp S Γ Δ (.arr A P)) :
      CEq U (.lam (.app t.wk (.var .z))) t
  -- &, ⊤
  | fst_pair {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (t : Cmp S Γ Δ P) (u : Cmp S Γ Δ Q) :
      CEq U (.fst (.pair t u)) t
  | snd_pair {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (t : Cmp S Γ Δ P) (u : Cmp S Γ Δ Q) :
      CEq U (.snd (.pair t u)) u
  | with_eta {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (t : Cmp S Γ Δ (.with_ P Q)) :
      CEq U (.pair (.fst t) (.snd t)) t
  | top_eta {Γ : Ctx S} {Δ : Stoup S} (t : Cmp S Γ Δ .top) : CEq U t .top
  -- ⊕, ∅
  /-- `match (inl t) {inl z₁. u₁; inr z₂. u₂} = u₁[t/z₁]` -/
  | match_beta_l {Γ : Ctx S} {Δ : Stoup S} {P Q Q' : CTy S.Base} (t : Cmp S Γ Δ P)
      (u₁ : Cmp S Γ (some P) Q') (u₂ : Cmp S Γ (some Q) Q') :
      CEq U (.match_ (.inl t) u₁ u₂) (u₁.ssubst t)
  | match_beta_r {Γ : Ctx S} {Δ : Stoup S} {P Q Q' : CTy S.Base} (t : Cmp S Γ Δ Q)
      (u₁ : Cmp S Γ (some P) Q') (u₂ : Cmp S Γ (some Q) Q') :
      CEq U (.match_ (.inr t) u₁ u₂) (u₂.ssubst t)
  /-- `match t {inl z₁. u[inl z₁/w]; inr z₂. u[inr z₂/w]} = u[t/w]` -/
  | match_eta {Γ : Ctx S} {Δ : Stoup S} {P Q Q' : CTy S.Base} (t : Cmp S Γ Δ (.oplus P Q))
      (u : Cmp S Γ (some (.oplus P Q)) Q') :
      CEq U (.match_ t (u.ssubst (.inl .stoup)) (u.ssubst (.inr .stoup))) (u.ssubst t)
  /-- `absurd t = u[t/w]` -/
  | empty_eta {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ .empty)
      (u : Cmp S Γ (some .empty) P) :
      CEq U (.absurd t) (u.ssubst t)
  -- data
  | pair_beta {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base} (v : Val S Γ A)
      (w : Val S Γ B) (e : Cmp S (B :: A :: Γ) Δ P) :
      CEq U (.letpair (.pair v w) e) (e.subst₂ v w)
  | pair_eta {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
      (v : Val S Γ (.prod A B)) (e : Cmp S (.prod A B :: Γ) Δ P) :
      CEq U (.letpair v (e.subst Subst.pair)) (e.subst₁ v)
  | case_beta_l {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base} (v : Val S Γ A)
      (e : Cmp S (A :: Γ) Δ P) (e' : Cmp S (B :: Γ) Δ P) :
      CEq U (.case (.inl v) e e') (e.subst₁ v)
  | case_beta_r {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base} (v : Val S Γ B)
      (e : Cmp S (A :: Γ) Δ P) (e' : Cmp S (B :: Γ) Δ P) :
      CEq U (.case (.inr v) e e') (e'.subst₁ v)
  | case_eta {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
      (v : Val S Γ (.sum A B)) (e : Cmp S (.sum A B :: Γ) Δ P) :
      CEq U (.case v (e.substTop (.inl (.var .z))) (e.substTop (.inr (.var .z)))) (e.subst₁ v)
  | zero_eta {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (v : Val S Γ .zero)
      (e : Cmp S (.zero :: Γ) Δ P) :
      CEq U (.abort v) (e.subst₁ v)
  -- let
  /-- `let x = v; e = e[v/x]` -/
  | let_beta {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base} (v : Val S Γ A)
      (e : Cmp S (A :: Γ) Δ P) :
      CEq U (.let_ v e) (e.subst₁ v)
  /-- `let z = t; u = u[t/z]` -/
  | slet_beta {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (t : Cmp S Γ Δ P)
      (u : Cmp S Γ (some P) Q) :
      CEq U (.slet t u) (u.ssubst t)
  -- iter
  /-- `iter s (z. t) = match t[s/z] {inl y. y; inr z'. iter z' (z. t)}` -/
  | iter_beta {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
      (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) :
      CEq U (.iter s t) (.match_ (t.ssubst s) .stoup (.iter .stoup t))
  /-- `u[iter s (z. t)/y] = iter s (z. match t {inl y. inl u; inr z'. inr z'})` -/
  | iter_nat {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ S₂' : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
      (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) (u : Cmp S Γ (some S₂.toC) S₂'.toC) :
      CEq U (u.ssubst (.iter s t)) (.iter (S₂ := S₂') s (.match_ t (.inl u) (.inr .stoup)))
  /-- `iter s (z₁. iter z₁ (z₂. t)) = iter s (z₂. match t {inl w. w; inr z'. inr z'})` -/
  | iter_codiag {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
      (t : Cmp S Γ (some S₁.toC) (.oplus (.oplus S₂.toC S₁.toC) S₁.toC)) :
      CEq U (.iter (S₂ := S₂) s (.iter (S₁ := S₁) (S₂ := .oplus S₂ S₁) .stoup t))
        (.iter (S₂ := S₂) s (.match_ t .stoup (.inr .stoup)))
  /-- if `match t {inl y. inl y; inr z. inr h} = t'[h/z']` then
  `iter s (z. t) = iter h[s/z] (z'. t')` -/
  | iter_unif {Γ : Ctx S} {Δ : Stoup S} {S₁ S₁' S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
      (h : Cmp S Γ (some S₁.toC) S₁'.toC)
      (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC))
      (t' : Cmp S Γ (some S₁'.toC) (.oplus S₂.toC S₁'.toC)) :
      U.ret h → CEq U (.match_ t (.inl .stoup) (.inr h)) (t'.ssubst h) →
      CEq U (.iter s t) (.iter (h.ssubst s) t')
  -- fix
  /-- `fix s (k. t) = t[⟨s, fix s (k. t)⟩/k]` -/
  | fix_beta {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
      (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
      CEq U (.fix s t) (t.ssubst (.pair s (.fix s t)))
  /-- `fix u[s/k₀] (k. t) = fix s (k'. t[⟨u[fst k'/k₀], snd k'⟩/k])` -/
  | fix_nat {Γ : Ctx S} {Δ : Stoup S} {L L' M : LTy S.Base} (s : Cmp S Γ Δ L'.toC)
      (u : Cmp S Γ (some L'.toC) L.toC) (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
      CEq U (.fix (u.ssubst s) t)
        (.fix (L := L') s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))))
  /-- `fix s (k₁. fix k₁ (k₂. t)) = fix s (k. t[⟨k, snd k⟩/k₂])` -/
  | fix_diag {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
      (t : Cmp S Γ (some (.with_ (.with_ L.toC M.toC) M.toC)) M.toC) :
      CEq U (.fix (L := L) s (.fix (L := .with_ L M) (M := M) .stoup t))
        (.fix (L := L) s (t.ssubst (.pair .stoup (.snd .stoup))))
  /-- if `t[⟨fst k, h[snd k/k]⟩/k] = h[t'/k]` then `fix s (k. t) = h[fix s (k. t')/k]` -/
  | fix_unif {Γ : Ctx S} {Δ : Stoup S} {L M M' : LTy S.Base} (s : Cmp S Γ Δ L.toC)
      (h : Cmp S Γ (some M'.toC) M.toC)
      (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC)
      (t' : Cmp S Γ (some (.with_ L.toC M'.toC)) M'.toC) :
      U.lab h →
      CEq U (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') →
      CEq U (.fix s t) (h.ssubst (.fix s t'))
end

/-- The derived rules for `U P := I ⊸ P`: `force (thunk t) = t`. -/
theorem CEq.force_thunk (U : Side S) {Γ : Ctx S} {P : CTy S.Base} (t : Cmp S Γ none P) :
    CEq U (.force (.thunk t)) t :=
  .trans (.lolli_beta _ _) (by simpa [Cmp.ssubst] using CEq.one_beta (U := U) t)

end EEC

end SSA
