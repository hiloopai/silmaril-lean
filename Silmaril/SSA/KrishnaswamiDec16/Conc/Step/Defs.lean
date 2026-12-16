module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Step.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesStep.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Par.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Step.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- A state of the model as a part of the calculus: no token, no obligation token. -/
abbrev stPartD16 (T : ThrModelD16 I) (h : W) : LPart 𝔸 W T.Fml := ((h, emp), Obs.none)

/-- A part beside the empty state is itself. -/
theorem join_stPart_empD16 (f : LPart 𝔸 W T.Fml) : Join (stPartD16 T emp) f f :=
  ⟨join_comm (join_emp f.1), Obs.join_none_left f.2⟩

theorem eq_of_join_stPart_empD16 {f qf : LPart 𝔸 W T.Fml} (h : Join (stPartD16 T emp) f qf) : qf = f :=
  join_func h (join_stPart_empD16 f)

end Ref

end SSA
