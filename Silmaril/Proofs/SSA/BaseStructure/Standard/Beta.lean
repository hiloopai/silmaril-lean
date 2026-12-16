module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Erase

/-!
# Exact effects for root contractions

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {m : Mode} {l k : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {P : Assn (Std.model 𝔸) Γ} {ε : Fx}

local macro "ok" : term => `(by unfold Regular; decide)

/-- S7 for let, products, sums and region stoup-let, with exactly the requested effect. -/
theorem reg_beta {r t : RTm (Std.model 𝔸) Γ l .reg} (b : RegBeta r t)
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L r P ε)) :
    Der Sg (HeapTypicality.effects 𝔸) (.reg m L t P ε) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.eqReg L r t P) := by
  obtain ⟨s⟩ := heap_structural 𝔸
  have he := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have hr := BaseStructure.reg_beta s b he
  have eq := reg_beta_eq s b (onMode_reg ok he (Mode.Below.part _))
  exact ⟨.eqEffectReg hr (.symmReg eq) (toMode_reg (toDer h) (Mode.Below.part _)), eq⟩

/-- S7 for jumps to lambdas, including the original region effect. -/
theorem arr_beta {A : Std.sig.Ty} {r : RTm (Std.model 𝔸) (A :: Γ) l .reg}
    {v : Tm Std.sig .pure Γ A}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L (.app (.lam r) v) P ε)) :
    Der Sg (HeapTypicality.effects 𝔸) (.reg m L (r.subst₁ v) P ε) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.eqReg L (.app (.lam r) v) (r.subst₁ v) P) := by
  obtain ⟨s⟩ := heap_structural 𝔸
  obtain ⟨_, hr, _⟩ := BaseStructure.arr_beta s (heap_arrowBounds 𝔸) (erase_reg h)
  have ht := Der.narrowReg hr (SubD.seq L .none)
  have hl := toMode_reg (toDer h) (Mode.Below.part _)
  have eq := Der.arrBeta hl (toMode_reg ht (Mode.Below.part _))
  exact ⟨.eqEffectReg ht (.symmReg eq) hl, eq⟩

/-- S7 for both projections, label stoup-let and fix unfolding, including total fix. -/
theorem lab_beta {t u : RTm (Std.model 𝔸) Γ l (.lab k)} (b : LabBeta t u)
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab m L t M)) :
    Der Sg (HeapTypicality.effects 𝔸) (.lab m L u M) ∧
    Der Sg (HeapTypicality.effects 𝔸) (.eqLab L t u M) := by
  obtain ⟨s⟩ := heap_structural 𝔸
  have he := On.narrowLab (rules := Regular) ok (erase_lab h) (SubD.seq L .none)
  have hu := BaseStructure.lab_beta s b he
  have hm : (M.seq .none).set .none = M.set .none := by rw [seq_none, LTyR.set_set]
  have eq := Der.effEqLab (lab_beta_eq s b (onMode_lab ok he (Mode.Below.part _))) rfl hm
  exact ⟨.eqEffectLab hu hm (.symmLab eq) (toMode_lab (toDer h) (Mode.Below.part _)), eq⟩

end SSA.BaseStructure.Standard.Proofs
