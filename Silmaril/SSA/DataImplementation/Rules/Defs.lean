module

public import Silmaril.SSA.DataImplementation.Logic.Thms
public import Silmaril.SSA.ImplementationMaps.Rules.Thms

/-! # Generator conditions for Krishnaswami's exact implementation theorem -/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Nom
open ImplementationMaps (argument)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

/-- Compare effects at corresponding contexts. Predicate meanings occur
contravariantly as well as covariantly in label judgments. -/
structure Effects (V : Values F I J) (E : EffAlg I) (D : EffAlg J) where
  send : ∀ {Γ}, E.E Γ → D.E (F.ctx Γ)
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
  le : ∀ {Γ} {P : Assn I Γ} {a b}, E.le P a b → D.le (V.assn P) (send a) (send b)
  pred : ∀ {Γ} (p : Pred) (a : E.E Γ), D.pred p (send a) ↔ E.pred p a

variable {V : Values F I J} {E : EffAlg I} {D : EffAlg J} (G : Effects V E D) (C : Calls F J)

theorem Effects.fx {Γ} (a : E.E Γ) : D.fx (G.send a) = E.fx a := by
  simp only [EffAlg.fx, G.pred]

def Effects.judgement : Judg I E → Judg J D
  | .reg m L r P a => .reg m (V.label L) (V.term C r) (V.assn P) (G.send a)
  | .lab m L t M => .lab m (V.label L) (V.term C t) (V.label M)
  | .eqReg L r s P => .eqReg (V.label L) (V.term C r) (V.term C s) (V.assn P)
  | .eqLab L t u M => .eqLab (V.label L) (V.term C t) (V.term C u) (V.label M)

/-- A retained operation has the indicated contract instance, effect and
freshness. An implementation has an unframed total derivation. -/
def Call.Correct (U : Specs J) (D : EffAlg J) (fresh : Prop) {Γ : Ctx T} :
    {A B : T.Ty} → Call J A B → Tm T .pure Γ A → Assn J Γ → Assn J (B :: Γ) → D.E Γ → Prop
  | _, _, .keep f, v, P, Q, a =>
      (fresh → U.fresh f) ∧ ∃ e : Tm T .pure Γ (U.sp f).G,
        P = (U.sp f).preAt v e ∧ Q = (U.sp f).postAt v e ∧ a = D.act f v
  | _, B, .code t, v, P, Q, a =>
      ¬fresh ∧ Der U D (.reg .tot (.arr B Q Fx.one) (t.subst (argument v)) P a)

/-- The built-in exchange with a fresh name. Primitive calls satisfy this
automatically. For code this is an instance of the source exchange obligation. -/
def Call.Exchange (U : Specs J) (D : EffAlg J) {A B : T.Ty} (c : Call J A B) : Prop :=
  ∀ {Γ l} (v : Tm T .pure Γ A) (r : RTm J (B :: .base J.loc :: Γ) l .reg) {L P a b},
    Der U D (.reg .part L (.new (c.run v.wk r)) P a) →
    Der U D (.reg .part L (c.run v (.new (r.ren Ren.swap))) P b) →
    Der U D (.eqReg L (.new (c.run v.wk r)) (c.run v (.new (r.ren Ren.swap))) P)

theorem Call.keep_exchange (U : Specs J) (D : EffAlg J) (f : T.EOp) :
    (Call.keep f).Exchange U D := by
  intro Γ l v r L P a b h k
  exact Der.newCommOp h k

/-- Obligations at primitive instructions and theory generators. Source
value equations are interpreted, so the value square already handles them. -/
structure Rules (U : Specs I) (Z : Specs J) : Prop where
  act : ∀ {Γ f} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G),
    (C f).Correct Z D (U.fresh f) (F.value v)
      (V.assn ((U.sp f).preAt v e)) (V.assn ((U.sp f).postAt v e)) (G.send (E.act f v))
  exchange : ∀ f, (C f).Exchange Z D
  ax : ∀ {Γ Δ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → ∀ (σ : Subst Γ Δ),
    Z.ax (V.label L) (V.term C r) (V.term C s) (V.assn P) ∨
    Der Z D (.eqReg ((V.label L).substS (F.sub σ)) ((V.term C r).subst (F.sub σ))
      ((V.term C s).subst (F.sub σ)) ((V.assn P).substS (F.sub σ)))
  thread : ∀ {Γ A} {r : RTm I Γ (.arr A) .reg}, r.Thr → (V.term C r).Thr

end SSA.Ref.DataImplementation
