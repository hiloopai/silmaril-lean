module

public import Silmaril.SSA.ImplementationMaps.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# Hypotheses of Neel Krishnaswami's *ssa-v2* §7.1

The assertion calculus uses semantic entailment. These are laws on the translations
of values, predicates and effects, and obligations at the generators of the theory.
-/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Structural and semantic side conditions of the refined calculus. Entailment
preservation follows from preservation of conjunction. -/
structure Logic (F : Syntax I) : Prop where
  val : ∀ {Γ A} (v : Tm S .pure Γ A) γ, I.val (F.value v) γ = I.val v γ
  pair : ∀ {Γ A B} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B),
    F.value (.pair v w) = .pair (F.value v) (F.value w)
  inl : ∀ {Γ A B} (v : Tm S .pure Γ A), F.value (.inl (B := B) v) = .inl (F.value v)
  inr : ∀ {Γ A B} (v : Tm S .pure Γ B), F.value (.inr (A := A) v) = .inr (F.value v)
  map : ∀ {Γ Δ} (P : Assn I Γ) (g : I.env Δ → I.env Γ) hg,
    F.assn (P.map g hg) = (F.assn P).map g hg
  pure : ∀ {Γ} (p : I.env Γ → Prop) hp, F.assn (.pure p hp) = .pure p hp
  emp : ∀ {Γ}, F.assn (Assn.emp (Γ := Γ)) = .emp
  and : ∀ {Γ} (P Q : Assn I Γ), F.assn (P.and Q) = (F.assn P).and (F.assn Q)
  or : ∀ {Γ} (P Q : Assn I Γ), F.assn (P.or Q) = (F.assn P).or (F.assn Q)
  star : ∀ {Γ} (P Q : Assn I Γ), F.assn (P.star Q) = (F.assn P).star (F.assn Q)
  ex : ∀ {Γ A} (P : Assn I (A :: Γ)), F.assn P.ex = (F.assn P).ex
  determinate : ∀ {Γ A} {P : Assn I (A :: Γ)},
    (∀ γ, (P.fam γ).Determinate) → ∀ γ, ((F.assn P).fam γ).Determinate
  functional : ∀ {Γ A} {P : Assn I (A :: Γ)},
    (∀ γ, (P.fam γ).Functional) → ∀ γ, ((F.assn P).fam γ).Functional
  singleton : ∀ {Γ} {P : Assn I Γ},
    (∀ γ, (P.sat γ).Subsingleton) → ∀ γ, ((F.assn P).sat γ).Subsingleton
  avail : ∀ {Γ A} {P : Assn I (A :: Γ)}, P.Avail → (F.assn P).Avail
  room : ∀ {Γ A} {P : Assn I Γ} {Q : Assn I (A :: Γ)}, P.Room Q → (F.assn P).Room (F.assn Q)
  availNu : ∀ {Γ A} {P : Assn I (A :: .base I.loc :: Γ)}, P.AvailNu → (F.assn P).AvailNu
  noChoice : ∀ {Γ A B} {P : Assn I (A :: B :: Γ)}, NoChoice P → NoChoice (F.assn P)

/-- The label language stores predicates of effects directly. Exact agreement of
these predicates allows transport through both jump and abstraction. -/
structure Effects (F : Syntax I) (E D : EffAlg I) where
  send : ∀ {Γ}, E.E Γ → D.E Γ
  one : ∀ {Γ}, send (E.one (Γ := Γ)) = D.one
  seq : ∀ {Γ} (a b : E.E Γ), send (E.seq a b) = D.seq (send a) (send b)
  join : ∀ {Γ} (a b : E.E Γ), send (E.join a b) = D.join (send a) (send b)
  star : ∀ {Γ} (a : E.E Γ), send (E.star a) = D.star (send a)
  wk : ∀ {Γ A} (a : E.E Γ), send (E.wk (A := A) a) = D.wk (send a)
  inhale : ∀ {Γ}, send (E.inhale (Γ := Γ)) = D.inhale
  exhale : ∀ {Γ}, send (E.exhale (Γ := Γ)) = D.exhale
  observe : ∀ {Γ}, send (E.observe (Γ := Γ)) = D.observe
  new : ∀ {Γ}, send (E.new (Γ := Γ)) = D.new
  par : ∀ {Γ}, send (E.par (Γ := Γ)) = D.par
  le : ∀ {Γ} {P : Assn I Γ} {a b}, E.le P a b → D.le (F.assn P) (send a) (send b)
  pred : ∀ {Γ} (p : Pred) (a : E.E Γ), D.pred p (send a) ↔ E.pred p a

variable {F : Syntax I} {E D : EffAlg I} (G : Effects F E D)

/-- Preserve the mode, translate effects and both sides of equations. -/
def Effects.judgement : Judg I E → Judg I D
  | .reg m L r P e => .reg m (F.label L) (F.term r) (F.assn P) (G.send e)
  | .lab m L t M => .lab m (F.label L) (F.term t) (F.label M)
  | .eqReg L r s P => .eqReg (F.label L) (F.term r) (F.term s) (F.assn P)
  | .eqLab L t u M => .eqLab (F.label L) (F.term t) (F.term u) (F.label M)

/-- An unchanged primitive has a matching target contract. An expanded primitive
has an unframed total typing at each instance, with a pure return label. -/
structure Actions (U V : Specs I) : Prop where
  kept : ∀ {f}, F.body f = none → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G),
    ∃ e' : Tm S .pure Γ (V.sp f).G,
      F.assn ((U.sp f).preAt v e) = (V.sp f).preAt (F.value v) e' ∧
      F.assn ((U.sp f).postAt v e) = (V.sp f).postAt (F.value v) e' ∧
      G.send (E.act f v) = D.act f (F.value v)
  fresh : ∀ {f}, U.fresh f → F.body f = none ∧ V.fresh f
  typed : ∀ {f t}, F.body f = some t → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G),
    Der V D (.reg .tot (.arr (S.etrg f) (F.assn ((U.sp f).postAt v e)) Fx.one)
      (t.subst (argument (F.value v))) (F.assn ((U.sp f).preAt v e)) (G.send (E.act f v)))

/-- Extra obligations for axioms, the built-in fresh-name commutation rule at
expanded actions, and the semantic thread premise of parallel composition. -/
structure Rules (U V : Specs I) : Prop extends Actions G U V where
  logic : Logic F
  ax : ∀ {Γ Δ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → ∀ (σ : Subst Γ Δ),
    V.ax (F.label L) (F.term r) (F.term s) (F.assn P) ∨
    Der V D (.eqReg ((F.label L).substS (F.sub σ)) ((F.term r).subst (F.sub σ))
      ((F.term s).subst (F.sub σ)) ((F.assn P).substS (F.sub σ)))
  newComm : ∀ {Γ l f t} (_ : F.body f = some t) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: .base I.loc :: Γ) l .reg) {L P a b},
    Der V D (.reg .part L (.new (call (some t) v.wk r)) P a) →
    Der V D (.reg .part L (call (some t) v (.new (r.ren Ren.swap))) P b) →
    Der V D (.eqReg L (.new (call (some t) v.wk r)) (call (some t) v (.new (r.ren Ren.swap))) P)
  thread : ∀ {Γ A} {r : RTm I Γ (.arr A) .reg}, r.Thr → (F.term r).Thr

end SSA.Ref.ImplementationMaps
