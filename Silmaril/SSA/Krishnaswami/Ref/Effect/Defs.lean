module

public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
public import Silmaril.SSA.Krishnaswami.Run.Div.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Effect.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Effect-dependent equations (note 4.10; proof 6.2)

`discard`, `duplicate`, `commute-ro` and `det`.  A region with one exit is a region whose stoup
is `(x : A) ⇒ −`; "run `c`, call the result `x`, continue with `r`" is `let k' = λx. r; c`.

Each lemma uses of the typing of `c` only `Ψ_π(P, c)`, which the judgement gives at any effects of
the exit.  The rule of the note is the instance at an exit with the effect `1`, where the
effect is that of `c` alone.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- The choice between two regions, by a ghost: `let b = inhale (b : 1 + 1. emp); case b {…}`. -/
abbrev RTm.choice (r r' : RTm I Γ l .reg) : RTm I Γ l .reg :=
  .inhale (.sum .unit .unit) Assn.emp (.case (.var .z) r.wk.wk r'.wk.wk)

theorem RTm.den_case_of_inl {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {γ : I.env Γ}
    {a : I.ty A} (hv : I.val v γ = Sum.inl a) (r₁ : RTm I (A :: Γ) l .reg)
    (r₂ : RTm I (B :: Γ) l .reg) : (RTm.case v r₁ r₂).den γ = r₁.den (γ, a) := by
  simp only [RTm.den, hv]

end Ref

end SSA
