module

public import Silmaril.SSA.TotalRunRules.Partial.Defs

/-! Relation to the unmodified derivations of Neel Krishnaswami. -/

public section

namespace SSA.TotalRunRules

open Designated Designated.Ref Nom
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N} {𝓔 : CEffAlg T}

variable {Sg : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
  {c : CRuleD16} {j : CJudg T 𝓔}

/-- Apply a released rule directly to restricted premises. -/
theorem DerOn.step (ok : R j.flag c) (mode : PartialInv c j)
    (h : RunOrder.Ref.CStep Sg 𝓔 Ax (DerOn Sg 𝓔 Ax R) c j) : DerOn Sg 𝓔 Ax R j :=
  .node ok mode h fun _ p => p

/-- Interpret a derivation in any predicate closed under the permitted steps. -/
theorem DerOn.induction_step {Y : CJudg T 𝓔 → Prop}
    (hs : ∀ c j, R j.flag c → PartialInv c j → RunOrder.Ref.CStep Sg 𝓔 Ax Y c j → Y j)
    (d : DerOn Sg 𝓔 Ax R j) : Y j := by
  induction d with
  | node ok mode step _ ih => exact hs _ _ ok mode (step.mono ih)

/-- Erasing the mode test gives an original derivation with exactly the same permissions. -/
theorem DerOn.erase (d : DerOn Sg 𝓔 Ax R j) : RunOrder.Ref.CDerOn Sg 𝓔 Ax R j :=
  DerOn.induction_step (fun _ _ ok _ step => step.toOn ok) d

/-- The calculi coincide if the flag of a typing excludes read-only strengthening. -/
theorem derOn_iff (no : ¬ R false .roInv) :
    DerOn Sg 𝓔 Ax R j ↔ RunOrder.Ref.CDerOn Sg 𝓔 Ax R j := by
  refine ⟨DerOn.erase, RunOrder.Ref.CDerOn.induction_step fun c _ ok st => ?_⟩
  refine DerOn.step ok (fun h => ?_) (st.mono fun _ p => p.2)
  subst c; cases st; exact (no ok).elim

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

/-- The selected rule in its original shape, with decision 69 on the added assertion. -/
theorem DerOn.roInv (ok : R false .roInv) (d : DerOn Sg 𝓔 Ax R (.reg .part L r P ε))
    (ro : 𝓔.pred .ro ε) (F' F : CAssn T Γ) (free : F'.LocksetFree) (δ : 𝓔.E Γ) :
    DerOn Sg 𝓔 Ax R (.reg .part (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) (𝓔.seq ε δ)) :=
  DerOn.step ok (fun _ => rfl) (.roInv .part d ro F' F (fun _ => free) δ)

/-- Precisely this final rule application is excluded in total mode. -/
theorem not_total_inv : ¬ PartialInv .roInv (CJudg.reg (𝓔 := 𝓔) .tot L r P ε) :=
  fun ok => Mode.noConfusion (ok rfl)

end SSA.TotalRunRules
