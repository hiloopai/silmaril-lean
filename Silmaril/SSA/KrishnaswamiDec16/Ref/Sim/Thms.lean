module

public import Silmaril.SSA.Krishnaswami.Ref.Sim.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Beta.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Sim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Sim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l k k' k'' : S.LTy}

theorem RTmD16.den_sim_left (t : RTmD16 I Γ (.prod k k') (.lab k')) (h : RTmD16 I Γ k'' (.lab k'))
    (γ : I.env Γ) :
    (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ =
      fun x => Tree.bind (t.den γ x) (Machine.hat (h.den γ)) :=
  RTmD16.proof_den_sim_left t h γ

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- fix-sim -/
theorem AgreeLabD16.fixSim {m₁ m₂ : Mode} {φ φ' φh : Fx} {K : LTyRD16 I Γ k} {M : LTyRD16 I Γ k'}
    {M' : LTyRD16 I Γ k''} {s : RTmD16 I Γ l (.lab k)} {t : RTmD16 I Γ (.prod k k') (.lab k')}
    {t' : RTmD16 I Γ (.prod k k'') (.lab k'')} {h : RTmD16 I Γ k'' (.lab k')}
    (ht : ValidLabD16 m₁ ((LTyRD16.prod K M).set Fx.one) t (M.set φ))
    (ht' : ValidLabD16 m₂ ((LTyRD16.prod K M').set Fx.one) t' (M'.set φ'))
    (hh : ValidLabD16 .tot (M'.set Fx.one) h (M.set φh)) (hside : φh.det ∨ (φ.det ∧ φ'.nb))
    (hsim : AgreeLabD16 (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    AgreeLabD16 (.fix s t) (h.ssubst (.fix s t')) M :=
  AgreeLabD16.proof_fixSim hE hI hW1 ht ht' hh hside hsim

end

end Ref

end SSA
