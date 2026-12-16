module

public import Silmaril.SSA.KrishnaswamiBridge.Sig.EEqv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/EEqv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated


variable {S : Sig}

/-! ## The choice, and the laws of `flip` -/

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L : S.LTy}

/-- `e ⊕ e'`: `let b = flip(); case b {ιl _. e; ιr _. e'}`. -/
def choice (F : S.Flip) (e e' : ETm 𝒩 Γ L .reg) : ETm 𝒩 Γ L .reg :=
  .op F.op F.unit (.case F.scrut e.wk.wk e'.wk.wk)

end ETm

open _root_.SSA.Designated.ETm in
/-- **The four laws of `flip`**, on erased regions (equations.md 4.7, 4.15). -/
inductive FlipAx (F : S.Flip) (𝒩 : S.ThrDes) : {Γ : Ctx S} → {L : S.LTy} →
    ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop
  /-- `flip-discard`: `let b = flip(); e = e` -/
  | discard {Γ : Ctx S} {L : S.LTy} (e : ETm 𝒩 Γ L .reg) :
      FlipAx F 𝒩 (.op F.op F.unit e.wk) e
  /-- `flip-swap`: `e ⊕ e' = e' ⊕ e` -/
  | swap {Γ : Ctx S} {L : S.LTy} (e e' : ETm 𝒩 Γ L .reg) :
      FlipAx F 𝒩 (choice F e e') (choice F e' e)
  /-- `flip-assoc`: `(e₁ ⊕ e₂) ⊕ e₃ = e₁ ⊕ (e₂ ⊕ e₃)` -/
  | assoc {Γ : Ctx S} {L : S.LTy} (e₁ e₂ e₃ : ETm 𝒩 Γ L .reg) :
      FlipAx F 𝒩 (choice F (choice F e₁ e₂) e₃) (choice F e₁ (choice F e₂ e₃))
  /-- `flip-commute`: `let b = flip(); let y = g(u); e = let y = g(u); let b = flip(); e` -/
  | commute {Γ : Ctx S} {L : S.LTy} (g : S.EOp) (u : Tm S .pure Γ (S.esrc g))
      (e : ETm 𝒩 (S.etrg g :: S.etrg F.op :: Γ) L .reg) :
      FlipAx F 𝒩 (.op F.op F.unit (.op g u.wk e))
        (.op g u (.op F.op F.unit (e.ren Ren.swap)))

/-! ## The judgement -/

open _root_.SSA.Designated.ETm in
/-- **The equality of erased terms**, `Γ | k : l ⊢ₑ e = e'` (equations.md 4.15), over the axioms
`Ax`: the rules of the equality of λ_lab (`LEqv`), a congruence for each former of threads and
locks, and the axioms under a substitution of values. -/
inductive EEqv {S : Sig} {𝒩 : S.ThrDes}
    (Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm 𝒩 Γ L P → ETm 𝒩 Γ L P → Prop
  | refl {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : ETm 𝒩 Γ L P) : EEqv Ax u u
  | symm {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : ETm 𝒩 Γ L P} : EEqv Ax u u' → EEqv Ax u' u
  | trans {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' u'' : ETm 𝒩 Γ L P} :
      EEqv Ax u u' → EEqv Ax u' u'' → EEqv Ax u u''
  /- congruence -/
  | fst_congr {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : ETm 𝒩 Γ L (.lab (.prod M₁ M₂))} :
      EEqv Ax t t' → EEqv Ax (fst t) (fst t')
  | snd_congr {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : ETm 𝒩 Γ L (.lab (.prod M₁ M₂))} :
      EEqv Ax t t' → EEqv Ax (snd t) (snd t')
  | pair_congr {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t t' : ETm 𝒩 Γ L (.lab M₁)} {s s' : ETm 𝒩 Γ L (.lab M₂)} :
      EEqv Ax t t' → EEqv Ax s s' → EEqv Ax (pair t s) (pair t' s')
  | lam_congr {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {r r' : ETm 𝒩 (A :: Γ) L .reg} :
      EEqv Ax r r' → EEqv Ax (lam r) (lam r')
  | fix_congr {Γ : Ctx S} {L L' M : S.LTy} {s s' : ETm 𝒩 Γ L (.lab L')} {t t' : ETm 𝒩 Γ (.prod L' M) (.lab M)} :
      EEqv Ax s s' → EEqv Ax t t' → EEqv Ax (fix s t) (fix s' t')
  | app_congr {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {t t' : ETm 𝒩 Γ L (.lab (.arr A))}
      {v v' : Tm S .pure Γ A} :
      EEqv Ax t t' → VEqv v v' → EEqv Ax (app t v) (app t' v')
  | let_congr {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {v v' : Tm S .pure Γ A}
      {r r' : ETm 𝒩 (A :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (let_ v r) (let_ v' r')
  | op_congr {Γ : Ctx S} {L : S.LTy} (f : S.EOp) {v v' : Tm S .pure Γ (S.esrc f)}
      {r r' : ETm 𝒩 (S.etrg f :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (op f v r) (op f v' r')
  | letpair_congr {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
      {r r' : ETm 𝒩 (B :: A :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (letpair v r) (letpair v' r')
  | case_congr {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
      {r₁ r₁' : ETm 𝒩 (A :: Γ) L .reg} {r₂ r₂' : ETm 𝒩 (B :: Γ) L .reg} :
      VEqv v v' → EEqv Ax r₁ r₁' → EEqv Ax r₂ r₂' → EEqv Ax (case v r₁ r₂) (case v' r₁' r₂')
  | abort_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ .zero} :
      VEqv v v' → EEqv Ax (ETm.abort (L := L) v) (ETm.abort v')
  | slet_congr {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {t t' : ETm 𝒩 Γ L (.lab M)} {u u' : ETm 𝒩 Γ M P} :
      EEqv Ax t t' → EEqv Ax u u' → EEqv Ax (slet t u) (slet t' u')
  /- ⇒ -/
  /-- `(λx. r)(v) = r[v/x]` -/
  | arr_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (r : ETm 𝒩 (A :: Γ) L .reg) (v : Tm S .pure Γ A) :
      EEqv Ax (app (lam r) v) (r.subst₁ v)
  /-- `λx. t(x) = t` -/
  | arr_eta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (t : ETm 𝒩 Γ L (.lab (.arr A))) :
      EEqv Ax (lam (app t.wk (.var .z))) t
  /- & and ⊤ -/
  | fst_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : ETm 𝒩 Γ L (.lab M₁)) (s : ETm 𝒩 Γ L (.lab M₂)) :
      EEqv Ax (fst (pair t s)) t
  | snd_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : ETm 𝒩 Γ L (.lab M₁)) (s : ETm 𝒩 Γ L (.lab M₂)) :
      EEqv Ax (snd (pair t s)) s
  | pair_eta {Γ : Ctx S} {L M₁ M₂ : S.LTy} (t : ETm 𝒩 Γ L (.lab (.prod M₁ M₂))) :
      EEqv Ax (pair (fst t) (snd t)) t
  | top_eta {Γ : Ctx S} {L : S.LTy} (t : ETm 𝒩 Γ L (.lab .top)) : EEqv Ax t top
  /- ×, +, 0 and let on regions -/
  /-- `let (x, y) = (v, w); r = r[v/x, w/y]` -/
  | letpair_beta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
      (r : ETm 𝒩 (B :: A :: Γ) L .reg) :
      EEqv Ax (letpair (.pair v w) r) (r.subst₂ v w)
  /-- `let (x, y) = v; r[(x, y)/w] = r[v/w]` -/
  | letpair_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      (r : ETm 𝒩 (.prod A B :: Γ) L .reg) :
      EEqv Ax (letpair v (r.subst Subst.pair)) (r.subst₁ v)
  /-- `case (ιl v) {ιl x. r₁; ιr y. r₂} = r₁[v/x]` -/
  | case_beta_l {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ A)
      (r₁ : ETm 𝒩 (A :: Γ) L .reg) (r₂ : ETm 𝒩 (B :: Γ) L .reg) :
      EEqv Ax (case (.inl v) r₁ r₂) (r₁.subst₁ v)
  /-- `case (ιr v) {ιl x. r₁; ιr y. r₂} = r₂[v/y]` -/
  | case_beta_r {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ B)
      (r₁ : ETm 𝒩 (A :: Γ) L .reg) (r₂ : ETm 𝒩 (B :: Γ) L .reg) :
      EEqv Ax (case (.inr v) r₁ r₂) (r₂.subst₁ v)
  /-- `case v {ιl x. r[ιl x/w]; ιr y. r[ιr y/w]} = r[v/w]` -/
  | case_eta {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      (r : ETm 𝒩 (.sum A B :: Γ) L .reg) :
      EEqv Ax (case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v)
  /-- `abort v = r[v/w]` for any `r` with `w : 0` -/
  | zero_eta {Γ : Ctx S} {L : S.LTy} (v : Tm S .pure Γ .zero) (r : ETm 𝒩 (.zero :: Γ) L .reg) :
      EEqv Ax (ETm.abort v) (r.subst₁ v)
  /-- `let x = v; r = r[v/x]` -/
  | let_beta {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) (r : ETm 𝒩 (A :: Γ) L .reg) :
      EEqv Ax (let_ v r) (r.subst₁ v)
  /-- `let k' = t; u = u[t/k']` -/
  | slet_beta {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (t : ETm 𝒩 Γ L (.lab M)) (u : ETm 𝒩 Γ M P) :
      EEqv Ax (slet t u) (u.ssubst t)
  /- fix -/
  /-- `fix s (k. t) = t[⟨s, fix s (k. t)⟩ / k]` -/
  | fix_beta {Γ : Ctx S} {L L' M : S.LTy} (s : ETm 𝒩 Γ L (.lab L')) (t : ETm 𝒩 Γ (.prod L' M) (.lab M)) :
      EEqv Ax (fix s t) (t.ssubst (pair s (fix s t)))
  /-- `fix u[s/k₀] (k. t) = fix s (k'. t[⟨u[fst k'/k₀], snd k'⟩ / k])` -/
  | fix_nat {Γ : Ctx S} {L₀ L L' M : S.LTy} (s : ETm 𝒩 Γ L₀ (.lab L')) (u : ETm 𝒩 Γ L' (.lab L))
      (t : ETm 𝒩 Γ (.prod L M) (.lab M)) :
      EEqv Ax (fix (u.ssubst s) t) (fix s (t.ssubst (pair (u.ssubst (fst stoup)) (snd stoup))))
  /-- `fix s (k₁. fix k₁ (k₂. t)) = fix s (k. t[⟨k, snd k⟩ / k₂])` -/
  | fix_diag {Γ : Ctx S} {L₀ L M : S.LTy} (s : ETm 𝒩 Γ L₀ (.lab L))
      (t : ETm 𝒩 Γ (.prod (.prod L M) M) (.lab M)) :
      EEqv Ax (fix s (fix stoup t)) (fix s (t.ssubst (pair stoup (snd stoup))))
  /-- uniformity: if `h` is pure and `t[⟨fst k, h[snd k/k]⟩ / k] = h[t'/k]`, then
  `fix s (k. t) = h[fix s (k. t') / k]` -/
  | fix_unif {Γ : Ctx S} {L₀ L M M' : S.LTy} (s : ETm 𝒩 Γ L₀ (.lab L)) (h : ETm 𝒩 Γ M' (.lab M))
      (t : ETm 𝒩 Γ (.prod L M) (.lab M)) (t' : ETm 𝒩 Γ (.prod L M') (.lab M')) :
      h.Pure →
      EEqv Ax (t.ssubst (pair (fst stoup) (h.ssubst (snd stoup)))) (h.ssubst t') →
      EEqv Ax (fix s t) (h.ssubst (fix s t'))
  /- threads and locks: a congruence each -/
  | fork_congr {Γ : Ctx S} {L : S.LTy} {c c' : ETm 𝒩 Γ (.arr .unit) .reg}
      {r r' : ETm 𝒩 (.base 𝒩.tid :: Γ) L .reg} :
      EEqv Ax c c' → EEqv Ax r r' → EEqv Ax (fork c r) (fork c' r')
  | join_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base 𝒩.tid)}
      {r r' : ETm 𝒩 Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (join v r) (join v' r')
  | detach_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base 𝒩.tid)}
      {r r' : ETm 𝒩 Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (detach v r) (detach v' r')
  | newlock_congr {Γ : Ctx S} {L : S.LTy} {r r' : ETm 𝒩 (.base 𝒩.lck :: Γ) L .reg} :
      EEqv Ax r r' → EEqv Ax (newlock r) (newlock r')
  | acquire_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base 𝒩.lck)}
      {r r' : ETm 𝒩 Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (acquire v r) (acquire v' r')
  | release_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base 𝒩.lck)}
      {r r' : ETm 𝒩 Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (release v r) (release v' r')
  | destroy_congr {Γ : Ctx S} {L : S.LTy} {v v' : Tm S .pure Γ (.base 𝒩.lck)}
      {r r' : ETm 𝒩 Γ L .reg} :
      VEqv v v' → EEqv Ax r r' → EEqv Ax (destroy v r) (destroy v' r')
  /- the axioms -/
  /-- `ax`: an axiom, under a substitution of values -/
  | ax {Γ₀ Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ₀ L .reg} (σ : Subst Γ₀ Γ) :
      Ax e e' → EEqv Ax (e.subst σ) (e'.subst σ)

namespace EEqv

variable {𝒩 : S.ThrDes}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
  {Γ Δ : Ctx S} {L L₀ M : S.LTy} {P : S.CTy} {A B : S.Ty}

open _root_.SSA.Designated.ETm

instance : Trans (EEqv Ax (Γ := Γ) (L := L) (P := P)) (EEqv Ax) (EEqv Ax) := ⟨EEqv.trans⟩

end EEqv

/-! ## An erased signature -/

/-- **An erased signature** (syntax.md 1.1): the base types, the pure instructions and the
actions; the designated things, which are the action `flip` and the base type `Loc` (`des`) and
the base types `Tid` and `Lock` of the thread layer (`thr`); and the axioms `EAx`, pairs of
erased regions. -/
structure ESig where
  /-- the base types, the pure instructions and the actions, with their types -/
  sig : Sig
  /-- the designated things of the base: `flip`, `Loc` -/
  des : sig.BaseDes
  /-- the designated names of the thread layer: `Tid`, `Lock` -/
  thr : sig.ThrDes
  /-- the axioms: pairs of erased regions -/
  EAx : ∀ {Γ : Ctx sig} {L : sig.LTy},
    ETm thr Γ L .reg → ETm thr Γ L .reg → Prop

namespace ESig

/-- the action of choice, `flip : 1 → 1 + 1` -/
abbrev flip (E : ESig) : E.sig.Flip := E.des.flip

/-- the type of locations -/
abbrev loc (E : ESig) : E.sig.Base := E.des.loc

/-- the type of thread names -/
abbrev tid (E : ESig) : E.sig.Base := E.thr.tid

/-- the type of lock names -/
abbrev lck (E : ESig) : E.sig.Base := E.thr.lck

/-- The erased terms of an erased signature. -/
abbrev Tm (E : ESig) (Γ : Ctx E.sig) (L : E.sig.LTy) (P : E.sig.CTy) : Type :=
  ETm E.thr Γ L P

/-- **The equality of erased terms of an erased signature**, `Γ | k : l ⊢ₑ e = e'`. -/
abbrev Eqv (E : ESig) {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy} (e e' : E.Tm Γ L P) : Prop :=
  EEqv E.EAx e e'

/-- The erased signature over `S` with the designated things `𝒟` and `𝒩`, whose axioms are the
four laws of `flip`. -/
def ofDes (S : Sig) (𝒟 : S.BaseDes) (𝒩 : S.ThrDes) : ESig where
  sig := S
  des := 𝒟
  thr := 𝒩
  EAx := FlipAx 𝒟.flip 𝒩

/-- The erased signature over `S` whose axioms are the four laws of `flip`. -/
def ofFlip (S : Sig) (flip : S.Flip) (loc tid lck : S.Base) : ESig :=
  ofDes S ⟨flip, loc⟩ ⟨tid, lck⟩

/-- An erased signature has the laws of `flip` when each is one of its axioms. -/
def HasFlipAx (E : ESig) : Prop :=
  ∀ {Γ : Ctx E.sig} {L : E.sig.LTy} {e e' : E.Tm Γ L .reg}, FlipAx E.flip E.thr e e' → E.EAx e e'

end ESig

end SSA.Designated
