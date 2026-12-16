module

public import Silmaril.SSA.DeadStorePremise.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! The sum of units offers two jumps without adding any resource or private name. -/

@[expose] public section
namespace SSA.DeadStorePremise.Proofs

open Nom Ref SepAlg Machine SSA.Std
open scoped Pointwise
noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem equiv : (model 𝔸).M.Equivariant := withGhost_equivariant equivariant
theorem invent : (model 𝔸).M.NoInvent := withGhost_noInvent noInvent Heap.w1

theorem bit_support (x : Bit) : supp (𝔸 := 𝔸) x = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => by cases x <;> rfl)

variable (γ : (model 𝔸).env Context) (v : Val 𝔸) (w : Heap 𝔸)

private abbrev family := (alternatives 𝔸).fam ((γ, v), PUnit.unit)

private theorem allowed (x : Bit) (p : Heap 𝔸) :
    p ∈ (family γ v).sat x ↔ (x = first ∨ v = .num 0) ∧ p = emp := by
  simp only [family, alternatives, Assn.fam, Assn.and, Assn.or, Assn.eq, Assn.pure,
    Assn.emp, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Model.val, Model.var, numT]
  rfl

private theorem choices : inhaleSet (family γ v) w = results v w := by
  have empty (x : Bit) : supp (𝔸 := 𝔸) (x, (emp : Heap 𝔸)) \ supp (family γ v) = ∅ := by
    simp only [supp_prod, bit_support, supp_emp, Finset.union_empty, Finset.empty_sdiff]
  ext o
  constructor
  · rintro ⟨x, p, t, i, j, _, r⟩
    obtain ⟨h, rfl⟩ := (allowed γ v x p).mp i
    obtain rfl := join_func j (join_emp w)
    exact ⟨x, h, by rw [empty] at r; exact r⟩
  · rintro ⟨x, i, rfl⟩
    refine ⟨x, emp, w, (allowed γ v x _).mpr ⟨i, rfl⟩, join_emp w, ?_, ?_⟩
    · rw [empty]; exact Finset.disjoint_empty_left _
    · rw [empty]

theorem choice_out :
    (model 𝔸).M.OutIs ((choose 𝔸).den ((γ, v), PUnit.unit)) w (results v w) := by
  have t : (choose 𝔸).den ((γ, v), PUnit.unit) =
      (model 𝔸).inhale (.sum .unit .unit) (family γ v) := by
    conv_rhs => rw [← Tree.bind_ret ((model 𝔸).inhale _ _)]
    unfold choose
    rw [RTm.den]
    congr 1
    funext x
    rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp only [RTm.den, Model.val, Model.var]
  rw [t]
  have h : (model 𝔸).M.step (inhaleA (.sum .unit .unit) (family γ v)) w =
      some (results v w) := congrArg some (choices γ v w)
  exact outIs_op h

end
end SSA.DeadStorePremise.Proofs
