module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseLab.Defs
import Silmaril.Proofs.SSA.KrishnaswamiInterpErasure.Conc.EraseLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLab.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable (T : ThrModel I 𝒩)

/-! ## (B2) -/

variable {T}

/-- **(B2)** (bridge.md 2.2): the tree of an erased term is the semantics of its translation to
λ_lab, at the interpretation of the model in the indexed Elgot Freyd category of thread trees. -/
theorem _root_.SSA.Designated.ETm.tree_toLab : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (e : ETm 𝒩 Γ l P) → LabTreeRel T Γ l P (T.labInterp.interpL e.toLab) (e.tree T) :=
  @_root_.SSA.Designated.ETm.proof_tree_toLab 𝔸 _ _ S 𝒟 𝒩 W _ I T

/-- The semantics determines the tree. -/
theorem _root_.SSA.Designated.SC.LabTreeRel.unique {Γ : Ctx S} {l : S.LTy} : {P : S.CTy} →
    {f : T.labInterp.LSem (T.labInterp.ctx Γ) (T.labInterp.lty l) P} → {g g' : I.env Γ → ErasedSem I l P} →
    LabTreeRel T Γ l P f g → LabTreeRel T Γ l P f g' → g = g' :=
  @_root_.SSA.Designated.SC.LabTreeRel.proof_unique 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ l

/-- (B2) for a region, from the side of the model: the tree of an erased region at an
environment is the semantics of its translation at that environment. -/
theorem _root_.SSA.Designated.ETm.tree_eq_interpL {Γ : Ctx S} {l : S.LTy} (e : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) :
    e.tree T γ = toValueTree I l.erase (T.labInterp.interpL e.toLab (T.labInterp.envOf Γ γ)) :=
  _root_.SSA.Designated.ETm.proof_tree_eq_interpL e γ

/-- **(B3a)** (bridge.md 2.3): two erased terms whose translations are equal in the equality of
λ_lab over the signature with the thread operations have one tree.  This is the soundness of
λ_lab in every indexed Elgot Freyd category (`Interp.sound_lab`), at the one of thread trees. -/
theorem _root_.SSA.Designated.ETm.tree_eq_of_toLab {Γ : Ctx S} {l : S.LTy} {P : S.CTy}
    {e e' : ETm 𝒩 Γ l P} (h : LEqv e.toLab e'.toLab) : e.tree T = e'.tree T := by
  have h₁ := ETm.tree_toLab (T := T) e
  rw [T.labInterp.sound_lab h] at h₁
  exact LabTreeRel.unique h₁ (ETm.tree_toLab e')

end Ref

end SSA.Designated
