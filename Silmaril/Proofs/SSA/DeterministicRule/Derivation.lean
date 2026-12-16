module

public import Silmaril.SSA.DeterministicRule.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms

/-! Interpret the recursive extension using Neel Krishnaswami's pinned soundness induction. -/

public section

namespace SSA.DeterministicRule.Proofs

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

theorem ofOn {R : CRule → Prop} {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    Der Sg 𝓔 Ax j :=
  CDerOn.induction_step (motive := Der Sg 𝓔 Ax)
    (fun _ _ _ hs => .rule hs fun _ h' => h'.2) h

/-- Only the signature of the *target* of the translation is enlarged.
An additional equation comes with a proof of typed equality at every input. -/
private def certified (Ax : CAx T) : CAx T := fun L r r' P => Ax L r r' P ∨ TEqAt L r r' P

/-- Ordinary laws use only typings from their premise predicate, even if that predicate
also contains arbitrary outer equations. -/
private theorem liftLaw {Ty : CJudg T 𝓔 → Prop} {b : Bool}
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty b L r r' P) :
    CLaw 𝓔 (certified Ax) (fun j => Ty j ∧ Inner j) b L r r' P := by
  cases h with
  | ax ha => exact .ax (.inl ha)
  | _ => rule_by_tag SSA.Ref.CLaw <;> first | assumption | exact ⟨by assumption, trivial⟩

/-- No outer equation is needed below an inner conclusion. This includes both
effect-transfer rules, whose premise has flag false. -/
private theorem liftStep {X : CJudg T 𝓔 → Prop} {c : CRule} {j : CJudg T 𝓔}
    (h : CStep Sg 𝓔 Ax X c j)
    (ih : ∀ i, X i → Inner i → CDer Sg 𝓔 (certified Ax) i) (hi : Inner j) :
    CDer Sg 𝓔 (certified Ax) j := by
  cases h with
  | law hl hp hr hr' =>
    exact .law (liftLaw hl) (fun i h => ih i (hp i h.1) h.2)
      (ih _ hr trivial) (ih _ hr' trivial)
  | _ =>
    rule_by_tag SSA.Ref.CDer <;>
      first | assumption | exact ih _ (by assumption) (by first | exact trivial | exact hi | rfl)

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)

include hE hI hW1 hW2 hL hLP hSg hAx

private theorem interpret {j : CJudg T 𝓔} (h : CDer Sg 𝓔 (certified Ax) j) (hi : Inner j) :
    j.Sem (fun _ => EqSem.ofTEq T hE hI hW1 hLP) (EffSem.std hE hI hW1 hL) := by
  have sound := CDer.sound_inner hE hI hW1 hW2 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔)
    (EqSem.ofTEq T hE hI hW1 hLP)
    (sat_ofTEq_inner (Ax := certified Ax) hE hI hW1 hL hLP hW2
      (fun ha hv hv' => ha.elim (fun a => hAx a hv hv') id))
    (keepsEff_ofTEq hE hI hW1 hL hLP) h
  cases j with
  | reg | lab => exact sound
  | eqReg b | eqLab b => change b = false at hi; subst b; exact sound

private theorem translate {j : CJudg T 𝓔} (h : Der Sg 𝓔 Ax j) :
    Inner j → CDer Sg 𝓔 (certified Ax) j := by
  induction h with
  | rule hs _ ih => exact liftStep hs ih
  | det _ hn _ hd hn' _ ih ih' ihc =>
    intro hi
    have left := ih trivial
    have right := ih' trivial
    have vl := interpret hE hI hW1 hW2 hL hLP hSg hAx left trivial
    have vr := interpret hE hI hW1 hW2 hL hLP hSg hAx right trivial
    have vc := interpret hE hI hW1 hW2 hL hLP hSg hAx (ihc hi) hi
    have eq := teqAt_det hE hI hW1 hL hLP ((ceqReg_ofTEq_iff_teqAt hE hI hW1 hLP).1 vc)
      vl.2 (𝓔.has_fx.2 hn) vr.2 (𝓔.has_fx.2 hd) (𝓔.has_fx.2 hn') vr.1 vl.1
    exact .law' (.ax (.inr eq)) left (.forgetReg right)

theorem soundInner {j : CJudg T 𝓔} (h : Der Sg 𝓔 Ax j) (hi : Inner j) :
    j.Sem (fun _ => EqSem.ofTEq T hE hI hW1 hLP) (EffSem.std hE hI hW1 hL) :=
  interpret hE hI hW1 hW2 hL hLP hSg hAx (translate hE hI hW1 hW2 hL hLP hSg hAx h hi) hi

end SSA.DeterministicRule.Proofs
