module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.SafetyNode.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Step.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {l : S.LTy}

/-- A state of the model as a part of the calculus: no token, no obligation token. -/
abbrev stPart (T : ThrModel I.toInterpretation) (h : W) : LPart 𝔸 W T.Fml := ((h, emp), Obs.none)

/-- A part beside the empty state is itself. -/
theorem join_stPart_emp (f : LPart 𝔸 W T.Fml) : Join (stPart T emp) f f :=
  ⟨join_comm (join_emp f.1), Obs.join_none_left f.2⟩

theorem eq_of_join_stPart_emp {f qf : LPart 𝔸 W T.Fml} (h : Join (stPart T emp) f qf) : qf = f :=
  join_func h (join_stPart_emp f)

end Ref

end SSA.Interpreted
