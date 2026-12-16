module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqCong.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Soundness of typing and of equality (notes/concurrent/theorems.md (T1), (T2), (T4))

Typing and equality are one definition (`CDer`, `Conc/Rules.lean`), and their soundness is one
induction.  It is for a set of rules (`CDerOn`, `Conc/MetaRules.lean`), so that what a rule asks is
asked only where the rule is used.

* `CJudg.Sem E Es j`: the meaning of a judgement.  A typing is valid, in its mode: it is safe, and it
  has the predicates of its effect, as `Es` reads them.  An equation with the flag `b` holds of the
  equality of thread trees `E b`: at each part of the precondition, for every environment, the
  denotations of its two sides are related; so both sides are valid (`CJudg.Sem.valid`).
* `CDerOn.sound`: **(T1) and (T2)**.  A judgement derivable with the rules `R` has its meaning, if
  - the model is equivariant and has (W1) and (W2), its actions invent no name and are local, each
    has its specification, and the generators have the predicates on segments that the algebra
    gives them (as for typing alone);
  - where `R` has the rule `law`: `E b` satisfies the laws at `b`, for each `b` (`EqSem.Sat`);
  - where `R` has a rule `eq-effect`: `E false` keeps the predicates of effects (`EqSem.KeepsEff`),
    which is (T4).
  The safety clause of `ro-inv` uses the effect clause of its premise, and the effect clause of
  `eq-effect` uses its equation, so the clauses and the two judgements are proved together.
  In the total mode `eq-effect` asks nothing more: the safety clause is that of the first premise,
  which is about the same term in the same mode, and the effect clause does not depend on the mode.
* `CDerOn.valid`: **(T1) without `eq-effect`**, with no hypothesis on equality.  A judgement derivable
  without the rules `eq-effect` is valid; for an equation, both sides are valid.  The equality is
  "both sides are safe" (`EqSem.ofSafe`), which satisfies every law.
* `CDer.sound`: the same as `CDerOn.sound` for all the rules.  `CDer.valid`: a derivable judgement is
  valid if there is an equality of thread trees that satisfies the laws that are not laws of threads
  and keeps the predicates of effects.  The equality for the flag `true` is not asked for: a typing
  does not depend on an equation with that flag.

`refill↓` and `new-inhale↓` are not rules beside another thread (syntax.md 3.10).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T}

/-- The meaning of a judgement.  `E b` is the equality of thread trees for the equations with the
flag `b`. -/
def CJudg.Sem (E : Bool → EqSem T) (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqReg (E b) L r r' P
  | .eqLab b L t t' M => CEqLab (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.Valid Es
  | j@(.lab _ _ _ _) => j.Valid Es

/-- Two equalities of thread trees, one for each flag. -/
def EqSem.pick (E₀ E₁ : EqSem T) : Bool → EqSem T
  | false => E₀
  | true => E₁

end Ref

end SSA
