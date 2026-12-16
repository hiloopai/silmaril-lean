module

public import Silmaril.SSA.ConcurrentCompleteness.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms

/-! Standard-model allocations for the converse of Krishnaswami's P6. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Ref Pool
open scoped ProdAlg

universe u

theorem forget_plug {𝔸 Fml X A : Type u} {S H : ActSig.{u}}
    {r r' : Fill 𝔸 S Fml H} (h : ∀ j γ, Tree.forget (r j γ) = Tree.forget (r' j γ))
    (Φ : A → PoolTraces.Head 𝔸 Fml S H X A) (a : A) :
    Tree.forget (PoolTraces.plug Φ r a) = Tree.forget (PoolTraces.plug Φ r' a) := by
  unfold PoolTraces.plug
  rw [Tree.forget_dagger, Tree.forget_dagger]
  apply congrArg (fun c => Tree.dagger c a)
  funext b
  cases Φ b with
  | bot | ret | node => rfl
  | hole j γ k => simp only [PoolTraces.body, Tree.forget_bind, h]

theorem forget_allocate {𝔸 Fml : Type u} {S : ActSig.{u}} (R R' : Fml) :
    Tree.forget (allocate (𝔸 := 𝔸) (S := S) R) = Tree.forget (allocate R') := by
  exact (Tree.forget_node (S := S) (.inr .newlock) R Tree.ret).trans
    (Tree.forget_node (S := S) (.inr .newlock) R' Tree.ret).symm

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

theorem den_region (n : ℕ) (γ : (Std.model 𝔸).env []) :
    (region 𝔸 n).den γ = allocate (𝔸 := 𝔸) (S := (Std.model 𝔸).sig) (⟨.emp, n⟩ : Std.Fml 𝔸) := by
  simp only [region, CTm.den, Std.val_var_z]
  exact Tree.bind_ret _

theorem typed {n m k : ℕ} (hk : k = n ∨ k = m) (μ : Mode) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) (fun _ _ _ _ => False) CRule.NoEqEffect
      (.reg μ (label 𝔸 n m) (region 𝔸 k) (pre 𝔸) (Fx.both Fx.nbOnly Fx.one)) := by
  unfold region
  refine CDerOn.conseq (by decide) μ (CDerOn.newlock (by decide) μ (F := pre 𝔸)
    (fun _ => Std.thr_precise _) (fun _ _ => Std.thr_noHeld _) ?_) ?_
  · refine Std.CDerOn.exit (fun _ h => h) μ (.var .z) (Fx.le_refl _) ?_
    intro γ q hq
    rw [Std.val_var_z]
    rcases hk with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq
  · rw [invariant, Std.fml_emp_assn, Std.emp_star]
    exact fun _ => Set.Subset.rfl

theorem valid {n m k : ℕ} (hk : k = n ∨ k = m) :
    CValidReg (label 𝔸 n m) (region 𝔸 k) (pre 𝔸) := by
  exact (CDerOn.valid_std Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.localAct
    Std.specs_valid (fun h => h.1 rfl) (fun h => h.2 rfl) (typed 𝔸 hk .part)).1

end SSA.ConcurrentCompleteness.Proofs
