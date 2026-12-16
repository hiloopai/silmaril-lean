module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Sim.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Beta.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Sim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Sim.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l k k' k'' : S.LTy}

theorem RTm.den_sim_left (t : RTm I♭ Γ (.prod k k') (.lab k')) (h : RTm I♭ Γ k'' (.lab k'))
    (γ : I.env Γ) :
    (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ =
      fun x => Tree.bind (t.den γ x) (Machine.hat (h.den γ)) :=
  RTm.proof_den_sim_left t h γ

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- fix-sim -/
theorem AgreeLab.fixSim {m₁ m₂ : Mode} {φ φ' φh : Fx} {K : LTyR I♭ Γ k} {M : LTyR I♭ Γ k'}
    {M' : LTyR I♭ Γ k''} {s : RTm I♭ Γ l (.lab k)} {t : RTm I♭ Γ (.prod k k') (.lab k')}
    {t' : RTm I♭ Γ (.prod k k'') (.lab k'')} {h : RTm I♭ Γ k'' (.lab k')}
    (ht : ValidLab m₁ ((LTyR.prod K M).set Fx.one) t (M.set φ))
    (ht' : ValidLab m₂ ((LTyR.prod K M').set Fx.one) t' (M'.set φ'))
    (hh : ValidLab .tot (M'.set Fx.one) h (M.set φh)) (hside : φh.det ∨ (φ.det ∧ φ'.nb))
    (hsim : AgreeLab (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    AgreeLab (.fix s t) (h.ssubst (.fix s t')) M :=
  AgreeLab.proof_fixSim hE hI hW1 ht ht' hh hside hsim

end

end Ref

end SSA.Designated
