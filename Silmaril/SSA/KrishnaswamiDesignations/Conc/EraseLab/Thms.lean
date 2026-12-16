module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseLab.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EraseLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLab.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable (T : ThrModel I.toInterpretation 𝒩)

/-! ## (B2) -/

variable {T}

/-- **(B2)** (bridge.md 2.2): the tree of an erased term is the semantics of its translation to
λ_lab, at the interpretation of the model in the indexed Elgot Freyd category of thread trees. -/
theorem _root_.SSA.Designated.ETm.den_toLab : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (e : ETm 𝒩 Γ l P) → LabRel T Γ l P (T.interp.interpL e.toLab) (e.den T) :=
  @_root_.SSA.Designated.ETm.proof_den_toLab 𝔸 _ _ S 𝒟 𝒩 W _ I T

/-- The semantics determines the tree. -/
theorem _root_.SSA.Designated.SC.LabRel.unique {Γ : Ctx S} {l : S.LTy} : {P : S.CTy} →
    {f : T.interp.LSem (T.interp.ctx Γ) (T.interp.lty l) P} → {g g' : I.env Γ → ESem I l P} →
    LabRel T Γ l P f g → LabRel T Γ l P f g' → g = g' :=
  @_root_.SSA.Designated.SC.LabRel.proof_unique 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ l

/-- (B2) for a region, from the side of the model: the tree of an erased region at an
environment is the semantics of its translation at that environment. -/
theorem _root_.SSA.Designated.ETm.den_eq_interpL {Γ : Ctx S} {l : S.LTy} (e : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) :
    ETm.den T e γ = toM I l.erase (T.interp.interpL e.toLab (T.interp.envOf Γ γ)) :=
  _root_.SSA.Designated.ETm.proof_den_eq_interpL e γ

/-- **(B3a)** (bridge.md 2.3): two erased terms whose translations are equal in the equality of
λ_lab over the signature with the thread operations have one tree.  This is the soundness of
λ_lab in every indexed Elgot Freyd category (`Interp.sound_lab`), at the one of thread trees. -/
theorem _root_.SSA.Designated.ETm.den_eq_of_toLab {Γ : Ctx S} {l : S.LTy} {P : S.CTy}
    {e e' : ETm 𝒩 Γ l P} (h : LEqv e.toLab e'.toLab) : e.den T = e'.den T := by
  have h₁ := ETm.den_toLab (T := T) e
  rw [T.interp.sound_lab h] at h₁
  exact LabRel.unique h₁ (ETm.den_toLab e')

end Ref

end SSA.Designated
