module

public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

open _root_.SSA.Std (SEOpD16 SPOp SBase)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Ref.CAx (iThr 𝔸)}

/-- The rule is not `ro-inv` and not `eq-effect`. -/
local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : CRuleD16.NoRoInv _))

theorem proof_casOnce_der (μ : Mode) :
    SSA.Lockset.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SBase.val) .unit) postC Fx.one) casOnce
        (Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) := by
  unfold casOnce effC
  -- alloc
  refine SSA.Lockset.Ref.CDerOn.conseq ok μ (SSA.Lockset.Ref.CDerOn.op (Sg := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inl SEOpD16.alloc) (F := Ref.obsA (iThr 𝔸) [] ⊤ ∅)
      (F' := (Ref.obsA (iThr 𝔸) [] ⊤ ∅).wk) ok μ
      (oldSpec 𝔸 (Counting.IFam 𝔸) SEOpD16.alloc).liftAnn (numA 0) .unit (fun _ => trivial)
      ((oldSpec 𝔸 (Counting.IFam 𝔸) SEOpD16.alloc).lift_exch _ _ _ _) ?_)
    (fun γ q hq => ⟨emp, q, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, hq, join_comm (join_emp q)⟩)
  -- alloc_at, with the family `lock c`: the step puts `c ↦ 0`, which is `lock(c)(0)`
  refine SSA.Lockset.Ref.CDerOn.conseq ok μ (SSA.Lockset.Ref.CDerOn.op (Sg := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inr Op.allocAt)
      (F := (OpSpec.postAt (sp := (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inl SEOpD16.alloc))
        (oldSpec 𝔸 (Counting.IFam 𝔸) SEOpD16.alloc).liftAnn (numA 0) .unit).star
        (Ref.obsA (iThr 𝔸) [] ⊤ ∅).wk)
      (F' := Ref.obsA (iThr 𝔸) _ ⊤ ∅) ok μ lockAnn (numA 0) .unit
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
  refine SSA.Lockset.Ref.CDerOn.conseq ok μ (SSA.Lockset.Ref.CDerOn.op (Sg := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inr Op.cas) (ξ := Comp.nil.c.c) (F := Ref.obsA (iThr 𝔸) _ ⊤ ∅)
      (F' := (OpSpec.takeAt (sp := (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inr Op.cas)) casAnn
        casArg .unit).star (Ref.obsA (iThr 𝔸) _ ⊤ ∅).wk)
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
  refine SSA.Lockset.Ref.CDerOn.conseq ok μ (SSA.Lockset.Ref.CDerOn.app (ξ := Comp.nil.c.c.c) ok μ (SSA.Lockset.Ref.CDerOn.stoup ok μ) (.var .z)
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

theorem proof_casOnce_run :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_inst (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    (proof_casOnce_der (Ax := fun _ _ _ _ => False) .part) fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_casOnce_returns (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m ∧
      ∀ B (x : Val 𝔸 ⊕ PUnit) V' m', RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
        (St.init (Tree.forget ((casOnce (𝔸 := 𝔸)).den
          (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))), Views.init V) m B x V' m' →
        x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1) := by
  have hp : (V, (emp : Mem 𝔸)) ∈ (over 𝔸).upPre {emp} :=
    ⟨(over 𝔸).erase_emp, (over 𝔸).cur_emp V⟩
  obtain ⟨hF, hX⟩ := proof_casOnce_run V emp m m hp (join_comm (join_emp m))
  refine ⟨hF, fun B x V' m' hx => ?_⟩
  obtain ⟨B₁, x₁, V₁, p', m₁, e, -, -, -, pm, ⟨O', hq⟩, -, -⟩ := hX B x V' m' hx ∅
  have h1 : x₁ = Sum.inr PUnit.unit ∨ x₁ = Sum.inl (Val.num 1) := hq.2
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 e
  have h3 : π • x = x₁ := congrArg Prod.fst hπ
  cases x with
  | inr u => exact Or.inl rfl
  | inl y =>
    rcases h1 with h1 | h1
    · rw [h1] at h3
      cases h3
    · rw [h1] at h3
      have h4 : π • y = Val.num 1 := Sum.inl.inj h3
      cases y with
      | num n => exact Or.inr (congrArg Sum.inl h4)
      | name a => cases h4

end

end RAV.Atomic

end SSA.Designated
