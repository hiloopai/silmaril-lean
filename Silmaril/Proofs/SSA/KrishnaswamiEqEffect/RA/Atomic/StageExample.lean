module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.StageEff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/StageExample.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open _root_.SSA.Designated.RAV.Atomic _root_.SSA.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Designated.Ref.CAx (iThr 𝔸)}

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : CRuleD16.NoRoInv _))

theorem proof_casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (Vff77e904.RAV.Atomic.aEff (iThr 𝔸)) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ (.arr (.sum (.base SSA.Std.SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) := by
  unfold casOnce effC
  refine CDerOn.conseq ok μ (CDerOn.op (𝒪 := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inl SSA.Std.SEOpD16.alloc) (F := Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅)
      (F' := (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅).wk) ok μ
      (oldSpec 𝔸 (Counting.IFam 𝔸) SSA.Std.SEOpD16.alloc).liftAnn (numA 0) .unit (fun _ => trivial)
      ((oldSpec 𝔸 (Counting.IFam 𝔸) SSA.Std.SEOpD16.alloc).lift_exch _ _ _ _) ?_)
    (fun γ q hq => ⟨emp, q, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, hq, join_comm (join_emp q)⟩)
  refine CDerOn.conseq ok μ (CDerOn.op (𝒪 := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
      (f := .inr Op.allocAt)
      (F := (OpSpec.postAt (sp := (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inl SSA.Std.SEOpD16.alloc))
        (oldSpec 𝔸 (Counting.IFam 𝔸) SSA.Std.SEOpD16.alloc).liftAnn (numA 0) .unit).star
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
  refine CDerOn.conseq ok μ (CDerOn.op (𝒪 := aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul)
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
  refine CDerOn.conseq ok μ (CDerOn.app (ξ := Comp.nil.c.c.c) ok μ (CDerOn.stoup ok μ) (.var .z)
      (Fx.le_refl _))
    fun γ q hq => ?_
  refine (congrArg (q ∈ ·) (subst_sat (T := iThr 𝔸) _ _ γ)).mpr ?_
  obtain ⟨γ, x⟩ := γ
  refine mem_at_of_eq (S := fun x' => postC.sat (γ.1.1, x')) (val_var_z_lg (γ, x)) ?_
  show q.2 = Obs.obs ⊤ ∅ ∧ (x = Sum.inr PUnit.unit ∨ x = Sum.inl (Val.num 1))
  obtain ⟨q₁, q₂, ⟨hat, hx⟩, ⟨q₃, q₄, h₃, h₄, hj'⟩, hj⟩ := hq
  constructor
  ·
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
  CDerOn.run_triple_inst (fun h => h.1 rfl) (fun _ h => h.2.1 rfl) (fun _ h => h.2.2 rfl)
    (proof_casOnce_der (Ax := fun _ _ _ _ => False) .part) fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_casOnce_er_run :
    RPoolTripleV (SSA.RAV.Atomic.mach 𝔸)
      (St.init ((casOnce (𝔸 := 𝔸)).erased.den₀ (iThr 𝔸)
        ((interp 𝔸 (Counting.IFam 𝔸)).cenv .nil (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre {emp}) (plusW (exitQ postC (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_er_inst (fun h => h.1 rfl) (fun _ h => h.2.1 rfl) (fun _ h => h.2.2 rfl)
    (proof_casOnce_der (Ax := fun _ _ _ _ => False) .part) fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

end

end RAV.Atomic

end SSA.Va743ddf4
