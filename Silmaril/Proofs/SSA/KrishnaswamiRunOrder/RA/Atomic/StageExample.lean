module

public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting _root_.SSA.Designated.RAV.Atomic

open _root_.SSA.Std (SEOpD16 SPOp SBase)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Designated.Ref.CAx (iThr 𝔸)}

/-- The rule is not `ro-inv` and not `eq-effect`. -/
local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : CRuleD16.NoRoInv _))

theorem proof_casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) := by
  unfold casOnce effC
  -- alloc
  refine CDerOn.conseq ok μ (CDerOn.op (Sg := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inl SEOpD16.alloc) (F := Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅)
      (F' := (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅).wk) ok μ
      (oldSpec 𝔸 (Counting.IFam 𝔸) SEOpD16.alloc).liftAnn (numA 0) .unit (fun _ => trivial)
      ((oldSpec 𝔸 (Counting.IFam 𝔸) SEOpD16.alloc).lift_exch _ _ _ _) ?_)
    (fun γ q hq => ⟨emp, q, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, hq, join_comm (join_emp q)⟩)
  -- alloc_at, with the family `lock c`: the step puts `c ↦ 0`, which is `lock(c)(0)`
  refine CDerOn.conseq ok μ (CDerOn.op (Sg := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inr Op.allocAt)
      (F := (OpSpec.postAt (sp := (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inl SEOpD16.alloc))
        (oldSpec 𝔸 (Counting.IFam 𝔸) SEOpD16.alloc).liftAnn (numA 0) .unit).star
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅).wk)
      (F' := Designated.Ref.obsA (iThr 𝔸) _ ⊤ ∅) ok μ lockAnn (numA 0) .unit
      (fun γ u => iapp_precise _ u) ?_ ?_)
    (fun γ q hq => ⟨emp, q, rfl, hq, join_comm (join_emp q)⟩)
  · rintro γ p ⟨p₀, p₁, ⟨q₁, q₂, h₁, h₂, hj⟩, h₃, hj₀⟩
    obtain rfl : p₁ = emp := h₃
    obtain rfl := join_func hj₀ (join_emp p₀)
    refine ⟨q₁, q₂, ⟨?_, h₁.2.2⟩, h₂, hj⟩
    have e1 : q₁.1.1.1 =
        Heap.single γ.1.2 ((interp 𝔸 (Counting.IFam 𝔸)).val ((numA 0).lg (c := Comp.nil)) γ.1.1) := h₁.1.1
    rw [val_numA_lg] at e1
    show q₁.1 ∈ isemW (Counting.iapp (Counting.IFam.lock γ.1.2)
      ((interp 𝔸 (Counting.IFam 𝔸)).val ((numA 0).lg (c := Comp.nil.c)) γ.1))
    rw [val_numA_lg, Counting.iapp_zero]
    exact ⟨Val.num 0, Or.inl rfl, Prod.ext (Prod.ext e1 h₁.1.2) h₁.2.1⟩
  -- cas(l, 0, 1), with the whole token of `lock c`: at the success the step takes `lock(c)(0)`
  -- and puts `lock(c)(1)`, which is `emp`; the thread keeps what is taken
  refine CDerOn.conseq ok μ (CDerOn.op (Sg := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inr Op.cas) (ξ := Comp.nil.c.c) (F := Designated.Ref.obsA (iThr 𝔸) _ ⊤ ∅)
      (F' := (OpSpec.takeAt (sp := (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inr Op.cas)) casAnn
        casArg .unit).star (Designated.Ref.obsA (iThr 𝔸) _ ⊤ ∅).wk)
      ok μ casAnn casArg .unit (fun _ => trivial) ?_ ?_)
    (fun γ q hq => by
      obtain ⟨q₁, q₂, h₁, h₂, hj⟩ := hq
      refine ⟨q₁, q₂, ?_, h₂, hj⟩
      exact mem_at_of_eq (S := fun l => atE (iThr 𝔸) 1 l (Counting.IFam.lock γ.1.2)) (casArg_loc γ) h₁)
  · intro γ p hp
    obtain ⟨γ, x⟩ := γ
    obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hp
    refine ⟨emp, p, ?_, ⟨p₂, p₁, h₂, h₁, join_comm hj⟩, join_comm (join_emp p)⟩
    cases x with
    | inl y => exact rfl
    | inr u =>
      refine ⟨?_, rfl⟩
      exact mem_at_of_eq (S := fun w => isemW (Counting.iapp (Counting.IFam.lock γ.1.2) w)) (casArg_new γ)
        (emp_mem_lock_one γ.1.2)
  -- the exit: at a failure the value seen is not `0` and `lock(c)` has a part at it, so it is `1`
  refine CDerOn.conseq ok μ (CDerOn.app (ξ := Comp.nil.c.c.c) ok μ (CDerOn.stoup ok μ) (.var .z)
      (Fx.le_refl _))
    fun γ q hq => ?_
  refine (congrArg (q ∈ ·) (subst_sat (T := iThr 𝔸) _ _ γ)).mpr ?_
  obtain ⟨γ, x⟩ := γ
  refine mem_at_of_eq (S := fun x' => postC.sat (γ.1.1, x')) (val_var_z_lg (γ, x)) ?_
  show q.2 = Obs.obs ⊤ ∅ ∧ (x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1))
  obtain ⟨q₁, q₂, ⟨hat, hx⟩, ⟨q₃, q₄, h₃, h₄, hj'⟩, hj⟩ := hq
  constructor
  · -- the obligation token is that of the frame
    obtain ⟨c₀, -, -, rfl⟩ := hat
    have e3 : q₃.2 = Obs.none := by
      cases x with
      | inl y => exact congrArg Prod.snd (show q₃ = emp from h₃)
      | inr u => exact h₃.2
    have e2 : Join Obs.none q₄.2 q₂.2 := e3 ▸ hj'.2
    rw [join_func hj.2 (join_comm (join_emp q₂.2)), join_func e2 (join_comm (join_emp q₄.2))]
    exact h₄.2
  · rcases hx with hx | ⟨y, hx, hy, ⟨r, hr⟩⟩
    · exact Or.inl hx
    · refine Or.inr (hx.trans (congrArg Sum.inl ?_))
      have hy0 : y ≠ Val.num 0 := fun e => hy (e.trans (casArg_old γ).symm)
      by_contra hy1
      have hr' : r ∈ isemW (Counting.iapp (Counting.IFam.lock γ.1.2) y) := hr
      rw [Counting.iapp_other _ hy0 hy1] at hr'
      exact hr'

end

end RAV.Atomic

end SSA.RunOrder
