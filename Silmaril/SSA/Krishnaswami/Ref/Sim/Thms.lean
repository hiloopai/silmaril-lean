module

public import Silmaril.SSA.Krishnaswami.Ref.Beta.Thms
public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ref.Sim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Sim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Simulation: the rule fix-sim (note 4.6; theory 3.11, 6.2 (d))

`AgreeLab.fixSim`: from `t[⟨fst k', h[snd k'/k']⟩/k'] = h[t'/k'] : M`, with `h` total, and `h` with one
outcome or `t` with one outcome and `t'` not blocking, `fix s (k'. t) = h[fix s (k'. t')/k'] : M`.

The effects `φ`, `φ'`, `φh` are those of `t`, `t'` and `h` alone, for one round: their typings are
at stoups whose labels have the effect `1`, `(K & M)^1 ⊢ t : M^φ` (note 4.6).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k k' k'' : S.LTy}

theorem RTm.den_sim_left (t : RTm I Γ (.prod k k') (.lab k')) (h : RTm I Γ k'' (.lab k'))
    (γ : I.env Γ) :
    (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ =
      fun x => Tree.bind (t.den γ x) (Machine.hat (h.den γ)) :=
  RTm.proof_den_sim_left t h γ

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- fix-sim -/
theorem AgreeLab.fixSim {m₁ m₂ : Mode} {φ φ' φh : Fx} {K : LTyR I Γ k} {M : LTyR I Γ k'}
    {M' : LTyR I Γ k''} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
    {t' : RTm I Γ (.prod k k'') (.lab k'')} {h : RTm I Γ k'' (.lab k')}
    (ht : ValidLab m₁ ((LTyR.prod K M).set Fx.one) t (M.set φ))
    (ht' : ValidLab m₂ ((LTyR.prod K M').set Fx.one) t' (M'.set φ'))
    (hh : ValidLab .tot (M'.set Fx.one) h (M.set φh)) (hside : φh.det ∨ (φ.det ∧ φ'.nb))
    (hsim : AgreeLab (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    AgreeLab (.fix s t) (h.ssubst (.fix s t')) M :=
  AgreeLab.proof_fixSim hE hI hW1 ht ht' hh hside hsim

end

end Ref

end SSA
