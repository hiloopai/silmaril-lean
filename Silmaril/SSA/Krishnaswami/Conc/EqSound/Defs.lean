module

public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (T2): soundness of equality, from what is asked of a model

The soundness of typing and of equality is one induction (`CDerOn.sound`, `Conc/Sound.lean`).  Here
is what it says of the equations.

`E : EqSem T` is an equality of thread trees at a part with the properties (D8) to (D10), and
`E.Sat Es 𝓔 Ax b` is (D11): `E` satisfies each law.  Then a derived equation holds of `E`: at each
part of the precondition, for every environment, the denotations of its two sides are related,
and both sides are valid.

* `CEqJ.Holds E j`: the equation `j` holds of `E`.
* `CEq.sound`: **(T2)**.  An equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws
  at `b` and `E false` keeps the predicates of effects (`EqSem.KeepsEff`): a typing premise of an
  equation may be derived with `eq-effect`.
* `CEq.sound_inner`: an equation derived without a law of threads holds of every `E` that satisfies
  the laws that are not laws of threads and keeps the predicates of effects.
* `CDerOn.eq_sound_of`: **(T2) for a set of rules**.  An equation with the flag `b` that is derived
  with the rules of `R` holds of every `E` that satisfies the laws at `b` and, if `R` has a rule
  `eq-effect`, keeps the predicates of effects.
* `CDerOn.eq_sound`: **(T2) without `eq-effect`**.  An equation with the flag `b` that is derived
  without the rules `eq-effect` holds of every `E` that satisfies the laws at `b`.
* `CDerOn.eq_valid`, `CDerOn.eq_valid_lab`: the two sides of an equation derived without `eq-effect`
  are valid, with no hypothesis on a model of equality or on the laws.  `CEq.valid`, `CEq.valid_lab`:
  the same for all the rules, from an equality that satisfies the laws that are not laws of threads
  and keeps the predicates of effects.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The equation holds of `E`. -/
def CEqJ.Holds (E : EqSem T) : CEqJ T → Prop
  | .reg L r r' P => CEqReg E L r r' P
  | .lab L t t' M => CEqLab E L t t' M

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

/-- **(T2)**: a derived equation with the flag `b` holds of `E b`, if each `E b` satisfies the laws at
`b` and `E false` keeps the predicates of effects: both sides are valid, and at each part of the
precondition, for every environment, their denotations are related. -/
theorem CEq.sound (E : Bool → EqSem T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) {j : CEqJ T} (h : CEq Sg 𝓔 Ax b j) : j.Holds (E b) := by
  cases j <;> exact CDer.sound hE hI hW1 hW2 hL hSg hG E hLaw hK h

/-- An equation derived without a law of threads holds of every `E` that satisfies the laws
that are not laws of threads and keeps the predicates of effects: of the inner equality `≈` of
(D12). -/
theorem CEq.sound_inner (E : EqSem T) (hLaw : E.Sat Es 𝓔 Ax false) (hK : E.KeepsEff Es)
    {j : CEqJ T} (h : CEq Sg 𝓔 Ax false j) : j.Holds E := by
  cases j <;> exact CDer.sound_inner hE hI hW1 hW2 hL hSg hG E hLaw hK h

end Ref

end SSA
