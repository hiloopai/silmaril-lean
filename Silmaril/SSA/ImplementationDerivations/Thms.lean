module

public import Silmaril.SSA.ImplementationDerivations.Defs
public import Silmaril.SSA.ImplementationDerivations.Bridge.Thms
public import Silmaril.SSA.ImplementationDerivations.Generators.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms
import Silmaril.Proofs.SSA.ImplementationDerivations.Rules
import Silmaril.Proofs.SSA.ImplementationDerivations.Calls

/-! Implementation of entire derivations of Neel Krishnaswami’s threaded calculus. -/

public section

namespace SSA.Ref.ImplementationDerivations

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {E : CEffAlg T} {D : CEffAlg (B.threads T)}
  {F : Translation T B} {G : Effects B E D}
  {U : Specs I} {V : Specs B.model} {X : CAx T} {Y : CAx (B.threads T)}
  {L : LTyR T.parts Γ l} {P Z : CAssn T Γ} {b : Bool}

/-- One typing with a formal argument and a specification ghost suffices
for every instance in `Actions.typed` when the target axioms admit substitution. -/
theorem instantiate (closed : CAx.SubstClosed Y) {f : S.EOp} (c : Body (B.threads T) f)
    (d : CDer V D Y (.reg .tot
      (.arr _ (liftA T ((U.sp f).postAt (Γ := [(U.sp f).G, S.esrc f]) (.var (.s .z)) (.var .z))) Fx.one)
      (c.subst (ImplementationMaps.argument (.var (.s .z))))
      (liftA T ((U.sp f).preAt (.var (.s .z)) (.var .z))) (G.send (E.act f (.var (.s .z))))))
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G) :
    CDer V D Y (.reg .tot (.arr _ (liftA T ((U.sp f).postAt v e)) Fx.one)
      (c.subst (ImplementationMaps.argument v)) (liftA T ((U.sp f).preAt v e)) (G.send (E.act f v))) :=
  Proofs.instantiate closed c d v e

/-- A framed call in either mode needs no axiom or commutation premise. -/
theorem Actions.typed_call (H : Actions F G U V Y) {m : Mode} {f : S.EOp} {a : D.E Γ}
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G)
    {r : CTm (B.threads T) (S.etrg f :: Γ) l .reg}
    (hr : CDer V D Y (.reg m L.wk r ((liftA T ((U.sp f).postAt v e)).star Z.wk) (D.wk a))) :
    CDer V D Y (.reg m L (call (F.body f) v r)
      ((liftA T ((U.sp f).preAt v e)).star Z) (D.seq (G.send (E.act f v)) a)) :=
  Proofs.typed_call H v e hr

theorem Actions.congr_call (H : Actions F G U V Y) {f : S.EOp}
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (U.sp f).G)
    {r s : CTm (B.threads T) (S.etrg f :: Γ) l .reg}
    (hr : CDer V D Y (.eqReg b L.wk r s ((liftA T ((U.sp f).postAt v e)).star Z.wk))) :
    CDer V D Y (.eqReg b L (call (F.body f) v r) (call (F.body f) v s)
      ((liftA T ((U.sp f).preAt v e)).star Z)) :=
  Proofs.congr_call H v e hr

variable (H : Rules F G U V X Y) {j : CJudg T E} {m : Mode}
  {r s : CTm T Γ l .reg} {t u : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

include H

/-- Induction on the entire pinned rule table, including nested typing
premises of laws and the two rules using unthreaded equations to change effects. -/
theorem Rules.preserve (d : CDer U E X j) : CDer V D Y (F.judgement G j) :=
  Proofs.preserve H d

theorem Rules.region {a : E.E Γ} (d : CDer U E X (.reg m L r P a)) :
    CDer V D Y (.reg m L (F.term r) P (G.send a)) := H.preserve d

theorem Rules.label (d : CDer U E X (.lab m L t M)) :
    CDer V D Y (.lab m L (F.term t) M) := H.preserve d

theorem Rules.regionEq (d : CDer U E X (.eqReg b L r s P)) :
    CDer V D Y (.eqReg b L (F.term r) (F.term s) P) := H.preserve d

theorem Rules.labelEq (d : CDer U E X (.eqLab b L t u M)) :
    CDer V D Y (.eqLab b L (F.term t) (F.term u) M) := H.preserve d

/-- Interpret the translated judgement under the target soundness hypotheses.
The target equality is indexed by the original thread flag. -/
theorem Rules.sound {Es : EffSem B.model}
    (hE : B.machine.Equivariant) (hI : B.machine.NoInvent)
    (w₁ : NomSepAlg.W1 𝔸 W) (w₂ : NomSepAlg.W2 𝔸 W) (loc : ∀ a, B.machine.LocalAct a)
    (sp : ∀ f, (V.sp f).Valid (V.fresh f)) (gens : EffGens Es V D)
    (eqs : Bool → EqSem (B.threads T)) (sat : ∀ b, (eqs b).Sat Es D Y b)
    (keeps : (eqs false).KeepsEff Es) (d : CDer U E X j) : (F.judgement G j).Sem eqs Es :=
  CDer.sound hE hI w₁ w₂ loc sp gens eqs sat keeps (H.preserve d)

end SSA.Ref.ImplementationDerivations
