module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Thms

/-!
# Pure control in Neel Krishnaswami's assertion calculus

The pinned `EffAlg` contains only the implications needed for soundness.
Here are the properties of the identity effect used for completeness.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested

open _root_.SSA Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W}

/-- The identity guarantees read-only, deterministic, nonblocking behavior,
survives weakening, and bounds the join of two identity effects. -/
structure PureEffects (e : EffAlg I) : Prop where
  one : ∀ Γ, e.fx (e.one (Γ := Γ)) = Fx.one
  wk : ∀ Γ A, e.wk (Γ := Γ) (A := A) e.one = e.one
  join : ∀ {Γ} (P : Assn I Γ), e.le P (e.join e.one e.one) e.one

/-- No instruction, ghost operation or parallel composition, at any depth. -/
def Pure {Γ : Ctx S} {l : S.LTy} {p : S.CTy} : RTm I Γ l p → Prop
  | .stoup | .top | .abort _ => True
  | .fst t | .snd t | .lam t | .app t _ | .let_ _ t | .letpair _ t => Pure t
  | .pair t u | .fix t u | .slet t u | .case _ t u => Pure t ∧ Pure u
  | .op .. | .inhale .. | .exhale .. | .observe .. | .new .. | .par .. => False

end Silmaril.SSA.AssertionFlowcharts.Nested
