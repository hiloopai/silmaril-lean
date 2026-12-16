module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms

/-!
# Satisfiability of sequential label assertions

Neel Krishnaswami defined the label syntax and judgments in `ssa-v2` at
`80df7eaef18731316a51ccf036a32b6eb662b033` and
`dc2923236a7349a66e9b3a9670d6590f23c112b5`.
The satisfiability criterion and compatibility proofs here are new to Silmaril.
-/

@[expose] public section

namespace SSA.Ref

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

/-- Each arrow in the label admits a state for at least one environment and
argument. One witness per arrow suffices because its effect is constant. -/
def LTyR.ArrowsSatisfiable : {l : S.LTy} → LTyR I Γ l → Prop
  | _, .arr _ Q _ => ∃ γ, (Q.sat γ).Nonempty
  | _, .prod L M => L.ArrowsSatisfiable ∧ M.ArrowsSatisfiable
  | _, .top => True

end SSA.Ref
