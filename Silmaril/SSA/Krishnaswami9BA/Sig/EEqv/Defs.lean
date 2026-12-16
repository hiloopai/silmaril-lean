module

public import Silmaril.SSA.Krishnaswami9BA.Sig.ETmSubst.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/EEqv.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The equality of erased terms (notes/concurrent/equations.md 4.15; plan decision 53)

A judgement of equality on the erased terms `ETm` of `Conc/Erase.lean`, at simple types and with
no assertion.  It depends on no model.

* `ETm.choice F e e'`: `e ⊕ e'`, for a designated action `F` of choice.  `ETm.choice_ren`,
  `ETm.choice_subst`.
* `FlipAx F tid lck`: **the four laws of `flip`**, on erased regions: `flip-discard`, `flip-swap`,
  `flip-assoc`, `flip-commute`.  `FlipAx.subst`: they are closed under substitution.
* `EEqv Ax e e'`: **the judgement** `Γ | k : l ⊢ₑ e = e'`, over a family `Ax` of axioms: the rules
  of the equality of λ_lab (`LEqv`), read on erased terms; a congruence for each of the seven
  formers of threads and locks; and `ax`, an axiom under a substitution of values.  A value in a
  former is compared by `VEqv`.
* `EEqv.equivalence`, and the congruences, which are its rules.
* `EEqv.ren`, `EEqv.wk`, `EEqv.subst`: it is closed under renaming and under substitution of
  values, for any `Ax`.
* `EEqv.mono`: more axioms, more equations.
* `LEqv.toE`: **the relation to `LEqv`**: two terms of λ_lab that are equal in `LEqv` are equal
  as erased terms, over any axioms.
* `ESig`: **an erased signature**: a signature with its designated action `flip`, its designated
  base types `Loc`, `Tid`, `Lock`, and its axioms `EAx`.  `ESig.Eqv`: its equality.
  `ESig.ofFlip`: the erased signature whose axioms are the four laws of `flip`.

Not here: closure under the substitution for the stoup (an axiom is under a substitution of
values only); the converse of `LEqv.toE` (conservativity over λ_lab).
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-! ## The choice, and the laws of `flip` -/

namespace ETm

variable {tid lck : S.Base} {Γ Δ : Ctx S} {L : S.LTy}

/-- `e ⊕ e'`: `let b = flip(); case b {ιl _. e; ιr _. e'}`. -/
def choice (F : S.Flip) (e e' : ETm S tid lck Γ L .reg) : ETm S tid lck Γ L .reg :=
  .op F.op F.unit (.case F.scrut e.wk.wk e'.wk.wk)

end ETm

open ETm in
/-- **The four laws of `flip`**, on erased regions (equations.md 4.7, 4.15). -/
inductive FlipAx (F : S.Flip) (tid lck : S.Base) : {Γ : Ctx S} → {L : S.LTy} →
    ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop
  /-- `flip-discard`: `let b = flip(); e = e` -/
  | discard {Γ : Ctx S} {L : S.LTy} (e : ETm S tid lck Γ L .reg) :
      FlipAx F tid lck (.op F.op F.unit e.wk) e
  /-- `flip-swap`: `e ⊕ e' = e' ⊕ e` -/
  | swap {Γ : Ctx S} {L : S.LTy} (e e' : ETm S tid lck Γ L .reg) :
      FlipAx F tid lck (choice F e e') (choice F e' e)
  /-- `flip-assoc`: `(e₁ ⊕ e₂) ⊕ e₃ = e₁ ⊕ (e₂ ⊕ e₃)` -/
  | assoc {Γ : Ctx S} {L : S.LTy} (e₁ e₂ e₃ : ETm S tid lck Γ L .reg) :
      FlipAx F tid lck (choice F (choice F e₁ e₂) e₃) (choice F e₁ (choice F e₂ e₃))
  /-- `flip-commute`: `let b = flip(); let y = g(u); e = let y = g(u); let b = flip(); e` -/
  | commute {Γ : Ctx S} {L : S.LTy} (g : S.EOp) (u : Tm S .pure Γ (S.esrc g))
      (e : ETm S tid lck (S.etrg g :: S.etrg F.op :: Γ) L .reg) :
      FlipAx F tid lck (.op F.op F.unit (.op g u.wk e))
        (.op g u (.op F.op F.unit (e.ren Ren.swap)))

/-! ## The judgement -/

open ETm in
/-- **The equality of erased terms**, `Γ | k : l ⊢ₑ e = e'` (equations.md 4.15), over the axioms
`Ax`: the rules of the equality of λ_lab (`LEqv`), a congruence for each former of threads and
locks, and the axioms under a substitution of values. -/
inductive EEqv {S : Sig} {tid lck : S.Base}
    (Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm S tid lck Γ L P → ETm S tid lck Γ L P → Prop
  | refl {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : ETm S tid lck Γ L P) : EEqv Ax u u
  | symm {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : ETm S tid lck Γ L P} : EEqv Ax u u' → EEqv Ax u' u
  | trans {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' u'' : ETm S tid lck Γ L P} :
      EEqv Ax u u' → EEqv Ax u' u'' → EEqv Ax u u''
  /- congruence -/
  | fst_congr {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : ETm S tid lck Γ L (.lab (.prod M₁ M₂))} :
      EEqv Ax t t' → EEqv Ax (fst t) (fst t')
  | snd_congr {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : ETm S tid lck Γ L (.lab (.prod M₁ M₂))} :
      EEqv Ax t t' → EEqv Ax (snd t) (snd t')
  | pair_congr {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : ETm S tid lck Γ L (.lab M₁)} {s s' : ETm S tid lck Γ L (.lab M₂)} :
      EEqv Ax t t' → EEqv Ax s s' → EEqv Ax (pair t s) (pair t' s')
  | lam_congr {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {r r' : ETm S tid lck (A :: Γ) L .reg} :
      EEqv Ax r r' → EEqv Ax (lam r) (lam r')
  | fix_congr {Γ : Ctx S} {L L' M : S.LTy} {s s' : ETm S tid lck Γ L (.lab L')} {t t' : ETm S tid lck Γ (.prod L' M) (.lab M)} :
      EEqv Ax s s' → EEqv Ax t t' → EEqv Ax (fix s t) (fix s' t')
  | app_congr {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {t t' : ETm S tid lck Γ L (.lab (.arr A))}
      {v v' : Tm S .pure Γ A} :
      EEqv Ax t t' → VEqv v v' → EEqv Ax (app t v) (app t' v')
  | let_congr {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {v v' : Tm S .pure Γ A}
      {r r' : ETm S tid lck (A :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (let_ v r) (let_ v' r')
  | op_congr {Γ : Ctx S} {L : S.LTy} (f : S.EOp) {v v' : Tm S .pure Γ (S.esrc f)}
      {r r' : ETm S tid lck (S.etrg f :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (op f v r) (op f v' r')
  | letpair_congr {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
      {r r' : ETm S tid lck (B :: A :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (letpair v r) (letpair v' r')
  | case_congr {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
      {r₁ r₁' : ETm S tid lck (A :: Γ) L .reg} {r₂ r₂' : ETm S tid lck (B :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r₁ r₁' → EEqv Ax r₂ r₂' → EEqv Ax (case v r₁ r₂) (case v' r₁' r₂')
  | abort_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ .zero} :
      VEqv v v' → EEqv Ax (.abort (L := L) v) (.abort v')
  | slet_congr {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {t t' : ETm S tid lck Γ L (.lab M)} {u u' : ETm S tid lck Γ M P} :
      EEqv Ax t t' → EEqv Ax u u' → EEqv Ax (slet t u) (slet t' u')
  /- ⇒ -/
  /-- `(λx. r)(v) = r[v/x]` -/
  | arr_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (r : ETm S tid lck (A :: Γ) L .reg) (v : Tm S .pure Γ A) :
      EEqv Ax (app (lam r) v) (r.subst₁ v)
  /-- `λx. t(x) = t` -/
  | arr_eta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (t : ETm S tid lck Γ L (.lab (.arr A))) :
      EEqv Ax (lam (app t.wk (.var .z))) t
  /- & and ⊤ -/
  | fst_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : ETm S tid lck Γ L (.lab M₁)) (s : ETm S tid lck Γ L (.lab M₂)) :
      EEqv Ax (fst (pair t s)) t
  | snd_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : ETm S tid lck Γ L (.lab M₁)) (s : ETm S tid lck Γ L (.lab M₂)) :
      EEqv Ax (snd (pair t s)) s
  | pair_eta {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : ETm S tid lck Γ L (.lab (.prod M₁ M₂))) :
      EEqv Ax (pair (fst t) (snd t)) t
  | top_eta {Γ : Ctx S} {L : S.LTy} (t : ETm S tid lck Γ L (.lab .top)) : EEqv Ax t top
  /- ×, +, 0 and let on regions -/
  /-- `let (x, y) = (v, w); r = r[v/x, w/y]` -/
  | letpair_beta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
      (r : ETm S tid lck (B :: A :: Γ) L .reg) :
      EEqv Ax (letpair (.pair v w) r) (r.subst₂ v w)
  /-- `let (x, y) = v; r[(x, y)/w] = r[v/w]` -/
  | letpair_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      (r : ETm S tid lck (.prod A B :: Γ) L .reg) :
      EEqv Ax (letpair v (r.subst Subst.pair)) (r.subst₁ v)
  /-- `case (ιl v) {ιl x. r₁; ιr y. r₂} = r₁[v/x]` -/
  | case_beta_l {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (r₁ : ETm S tid lck (A :: Γ) L .reg) (r₂ : ETm S tid lck (B :: Γ) L .reg) :
      EEqv Ax (case (.inl v) r₁ r₂) (r₁.subst₁ v)
  /-- `case (ιr v) {ιl x. r₁; ιr y. r₂} = r₂[v/y]` -/
  | case_beta_r {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ B)
      (r₁ : ETm S tid lck (A :: Γ) L .reg) (r₂ : ETm S tid lck (B :: Γ) L .reg) :
      EEqv Ax (case (.inr v) r₁ r₂) (r₂.subst₁ v)
  /-- `case v {ιl x. r[ιl x/w]; ιr y. r[ιr y/w]} = r[v/w]` -/
  | case_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      (r : ETm S tid lck (.sum A B :: Γ) L .reg) :
      EEqv Ax (case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v)
  /-- `abort v = r[v/w]` for any `r` with `w : 0` -/
  | zero_eta {Γ : Ctx S} {L : S.LTy} (v : Tm S .pure Γ .zero) (r : ETm S tid lck (.zero :: Γ) L .reg) :
      EEqv Ax (.abort v) (r.subst₁ v)
  /-- `let x = v; r = r[v/x]` -/
  | let_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) (r : ETm S tid lck (A :: Γ) L .reg) :
      EEqv Ax (let_ v r) (r.subst₁ v)
  /-- `let k' = t; u = u[t/k']` -/
  | slet_beta {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (t : ETm S tid lck Γ L (.lab M)) (u : ETm S tid lck Γ M P) :
      EEqv Ax (slet t u) (u.ssubst t)
  /- fix -/
  /-- `fix s (k. t) = t[⟨s, fix s (k. t)⟩ / k]` -/
  | fix_beta {Γ : Ctx S} {L L' M : S.LTy} (s : ETm S tid lck Γ L (.lab L')) (t : ETm S tid lck Γ (.prod L' M) (.lab M)) :
      EEqv Ax (fix s t) (t.ssubst (pair s (fix s t)))
  /-- `fix u[s/k₀] (k. t) = fix s (k'. t[⟨u[fst k'/k₀], snd k'⟩ / k])` -/
  | fix_nat {Γ : Ctx S} {L₀ L L' M : S.LTy} (s : ETm S tid lck Γ L₀ (.lab L')) (u : ETm S tid lck Γ L' (.lab L))
      (t : ETm S tid lck Γ (.prod L M) (.lab M)) :
      EEqv Ax (fix (u.ssubst s) t) (fix s (t.ssubst (pair (u.ssubst (fst stoup)) (snd stoup))))
  /-- `fix s (k₁. fix k₁ (k₂. t)) = fix s (k. t[⟨k, snd k⟩ / k₂])` -/
  | fix_diag {Γ : Ctx S} {L₀ L M : S.LTy} (s : ETm S tid lck Γ L₀ (.lab L))
      (t : ETm S tid lck Γ (.prod (.prod L M) M) (.lab M)) :
      EEqv Ax (fix s (fix stoup t)) (fix s (t.ssubst (pair stoup (snd stoup))))
  /-- uniformity: if `h` is pure and `t[⟨fst k, h[snd k/k]⟩ / k] = h[t'/k]`, then
  `fix s (k. t) = h[fix s (k. t') / k]` -/
  | fix_unif {Γ : Ctx S} {L₀ L M M' : S.LTy} (s : ETm S tid lck Γ L₀ (.lab L)) (h : ETm S tid lck Γ M' (.lab M))
      (t : ETm S tid lck Γ (.prod L M) (.lab M)) (t' : ETm S tid lck Γ (.prod L M') (.lab M')) :
      h.Pure →
      EEqv Ax (t.ssubst (pair (fst stoup) (h.ssubst (snd stoup)))) (h.ssubst t') →
      EEqv Ax (fix s t) (h.ssubst (fix s t'))
  /- threads and locks: a congruence each -/
  | fork_congr {Γ : Ctx S} {L : S.LTy} {c c' : ETm S tid lck Γ (.arr .unit) .reg}
      {r r' : ETm S tid lck (.base tid :: Γ) L .reg} :
      EEqv Ax c c' → EEqv Ax r r' → EEqv Ax (fork c r) (fork c' r')
  | join_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base tid)}
      {r r' : ETm S tid lck Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (join v r) (join v' r')
  | detach_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base tid)}
      {r r' : ETm S tid lck Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (detach v r) (detach v' r')
  | newlock_congr {Γ : Ctx S} {L : S.LTy} {r r' : ETm S tid lck (.base lck :: Γ) L .reg} :
      EEqv Ax r r' → EEqv Ax (newlock r) (newlock r')
  | acquire_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base lck)}
      {r r' : ETm S tid lck Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (acquire v r) (acquire v' r')
  | release_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base lck)}
      {r r' : ETm S tid lck Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (release v r) (release v' r')
  | destroy_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base lck)}
      {r r' : ETm S tid lck Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (destroy v r) (destroy v' r')
  /- the axioms -/
  /-- `ax`: an axiom, under a substitution of values -/
  | ax {Γ₀ Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ₀ L .reg} (σ : Subst Γ₀ Γ) :
      Ax e e' → EEqv Ax (e.subst σ) (e'.subst σ)

namespace EEqv

variable {tid lck : S.Base}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop}
  {Γ Δ : Ctx S} {L L₀ M : S.LTy} {P : S.CTy} {A B : S.Ty}

open ETm

instance : Trans (EEqv Ax (Γ := Γ) (L := L) (P := P)) (EEqv Ax) (EEqv Ax) := ⟨EEqv.trans⟩

end EEqv

/-! ## An erased signature -/

/-- **An erased signature** (syntax.md 1.1): the base types, the pure instructions and the
actions; the designated action `flip` and the designated base types `Loc`, `Tid`, `Lock`; and the
axioms `EAx`, pairs of erased regions. -/
structure ESig where
  /-- the base types, the pure instructions and the actions, with their types -/
  sig : Sig
  /-- the action of choice, `flip : 1 → 1 + 1` -/
  flip : sig.Flip
  /-- the type of locations -/
  loc : sig.Base
  /-- the type of thread names -/
  tid : sig.Base
  /-- the type of lock names -/
  lck : sig.Base
  /-- the axioms: pairs of erased regions -/
  EAx : ∀ {Γ : Ctx sig} {L : sig.LTy},
    ETm sig tid lck Γ L .reg → ETm sig tid lck Γ L .reg → Prop

namespace ESig

/-- The erased terms of an erased signature. -/
abbrev Tm (E : ESig) (Γ : Ctx E.sig) (L : E.sig.LTy) (P : E.sig.CTy) : Type :=
  ETm E.sig E.tid E.lck Γ L P

/-- **The equality of erased terms of an erased signature**, `Γ | k : l ⊢ₑ e = e'`. -/
abbrev Eqv (E : ESig) {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy} (e e' : E.Tm Γ L P) : Prop :=
  EEqv E.EAx e e'

/-- The erased signature over `S` whose axioms are the four laws of `flip`. -/
def ofFlip (S : Sig) (flip : S.Flip) (loc tid lck : S.Base) : ESig where
  sig := S
  flip := flip
  loc := loc
  tid := tid
  lck := lck
  EAx := FlipAx flip tid lck

/-- An erased signature has the laws of `flip` when each is one of its axioms. -/
def HasFlipAx (E : ESig) : Prop :=
  ∀ {Γ : Ctx E.sig} {L : E.sig.LTy} {e e' : E.Tm Γ L .reg}, FlipAx E.flip E.tid E.lck e e' → E.EAx e e'

end ESig

end SSA
