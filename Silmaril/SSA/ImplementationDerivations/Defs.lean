module

public import Silmaril.SSA.ImplementationDerivations.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms

/-!
# Generator obligations for threaded implementation maps

New morphism conditions over Neel Krishnaswami’s threaded rule table.
See NOTICES/KrishnaswamiSSA. All assertions and formula levels retain
their meanings, including the assertions of the obligation tokens.
-/

@[expose] public section

namespace SSA.Ref.ImplementationDerivations

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

/-- The translation of effects. Primitive effects can change to the
effects of bodies. Label annotations record the three predicates. -/
structure Effects (B : Runtime I) (E : CEffAlg T) (D : CEffAlg (B.threads T)) where
  send : ∀ {Γ}, E.E Γ → D.E Γ
  one : ∀ {Γ}, send (E.one (Γ := Γ)) = D.one
  seq : ∀ {Γ} (a b : E.E Γ), send (E.seq a b) = D.seq (send a) (send b)
  join : ∀ {Γ} (a b : E.E Γ), send (E.join a b) = D.join (send a) (send b)
  par : ∀ {Γ} (a b : E.E Γ), send (E.par a b) = D.par (send a) (send b)
  star : ∀ {Γ} (a : E.E Γ), send (E.star a) = D.star (send a)
  subst : ∀ {Γ Δ} (σ : Subst Γ Δ) (a : E.E Γ), send (E.subst σ a) = D.subst σ (send a)
  inhale : ∀ {Γ}, send (E.inhale (Γ := Γ)) = D.inhale
  exhale : ∀ {Γ}, send (E.exhale (Γ := Γ)) = D.exhale
  observe : ∀ {Γ}, send (E.observe (Γ := Γ)) = D.observe
  new : ∀ {Γ}, send (E.new (Γ := Γ)) = D.new
  fork : ∀ {Γ}, send (E.fork (Γ := Γ)) = D.fork
  joinT : ∀ {Γ} (v : Tm S .pure Γ (.base T.tid)), send (E.joinT v) = D.joinT v
  detach : ∀ {Γ} (v : Tm S .pure Γ (.base T.tid)), send (E.detach v) = D.detach v
  newlock : ∀ {Γ}, send (E.newlock (Γ := Γ)) = D.newlock
  acquire : ∀ {Γ} (v : Tm S .pure Γ (.base T.lck)), send (E.acquire v) = D.acquire v
  acquire1 : ∀ {Γ} (v : Tm S .pure Γ (.base T.lck)), send (E.acquire1 v) = D.acquire1 v
  release : ∀ {Γ} (v : Tm S .pure Γ (.base T.lck)), send (E.release v) = D.release v
  destroy : ∀ {Γ} (v : Tm S .pure Γ (.base T.lck)), send (E.destroy v) = D.destroy v
  le : ∀ {Γ} {P : CAssn T Γ} {a b}, E.le P a b → D.le P (send a) (send b)
  pred : ∀ {Γ} (π : Pred) (a : E.E Γ), D.pred π (send a) ↔ E.pred π a

variable {E : CEffAlg T} {D : CEffAlg (B.threads T)}
  (F : Translation T B) (G : Effects B E D)

theorem Effects.fx (e : E.E Γ) : D.fx (G.send e) = E.fx e := by
  simp only [CEffAlg.fx, G.pred]

theorem Effects.wk {A} (e : E.E Γ) : G.send (E.wk (A := A) e) = D.wk (G.send e) := by
  rw [E.wk_eq, G.subst, D.wk_eq]

/-- Retain both the mode and the permission to use thread equations. -/
def Translation.judgement : CJudg T E → CJudg (B.threads T) D
  | .reg m L r P a => .reg m L (F.term r) P (G.send a)
  | .lab m L t M => .lab m L (F.term t) M
  | .eqReg b L r s P => .eqReg b L (F.term r) (F.term s) P
  | .eqLab b L t u M => .eqLab b L (F.term t) (F.term u) M

/-- Conditions at generators only. The kept specifications agree after
instantiating the ghost, which may differ between theories. -/
structure Actions (U : Specs I) (V : Specs B.model) (Y : CAx (B.threads T)) : Prop where
  kept : ∀ {f}, F.body f = none → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G),
    ∃ e' : Tm S .pure Γ (V.sp f).G,
      liftA T ((U.sp f).preAt v e) = liftA (B.threads T) ((V.sp f).preAt v e') ∧
      liftA T ((U.sp f).postAt v e) = liftA (B.threads T) ((V.sp f).postAt v e') ∧
      G.send (E.act f v) = D.act f v
  fresh : ∀ {f}, U.fresh f → F.body f = none ∧ V.fresh f
  typed : ∀ {f c}, F.body f = some c → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G),
    CDer V D Y (.reg .tot (.arr _ (liftA T ((U.sp f).postAt v e)) Fx.one)
      (c.subst (ImplementationMaps.argument v)) (liftA T ((U.sp f).preAt v e)) (G.send (E.act f v)))

/-- Local bodies preserve the two fork movement laws. Require exact
axioms and exchange with a fresh name at the weaker flag. -/
structure Rules (U : Specs I) (V : Specs B.model) (X : CAx T) (Y : CAx (B.threads T)) : Prop
    extends Actions F G U V Y where
  localBody : ∀ f c, F.body f = some c → c.Local
  ax : ∀ {Γ l} {L : LTyR T.parts Γ l} {r s P}, X L r s P →
    Y L (F.term r) (F.term s) P ∨ CDer V D Y (.eqReg false L (F.term r) (F.term s) P)
  newComm : ∀ {Γ l f c}, F.body f = some c → ∀ (v : Tm S .pure Γ (S.esrc f))
    (r : CTm (B.threads T) (S.etrg f :: .base I.loc :: Γ) l .reg) {L P a b},
    CDer V D Y (.reg .part L (.new (call (some c) v.wk r)) P a) →
    CDer V D Y (.reg .part L (call (some c) v (.new (r.ren Ren.swap))) P b) →
    CDer V D Y (.eqReg false L (.new (call (some c) v.wk r))
      (call (some c) v (.new (r.ren Ren.swap))) P)

end SSA.Ref.ImplementationDerivations
