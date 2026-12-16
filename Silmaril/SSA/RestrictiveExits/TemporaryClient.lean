module

public import Silmaril.SSA.RestrictiveExits.Temporary
import Silmaril.Proofs.SSA.RestrictiveExits.Temporary

/-! Both sides allocate. The original read-only grade comes from allocFree.
The restrictive exit keeps a stored pointer exactly, including a dangling one. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Temporary

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Std
open scoped ProdAlg

theorem witness (a b : ℕ) : ∃ w ∈ formula.assn.sat (((), b), a), w.1.1 = Heap.single a (.name b) :=
  Proofs.Temporary.witness a b

/-- Address 1 is compatible with the heap as a new key, yet cannot be an
operational allocation result, regardless of the bound set and final heap. -/
theorem mismatch : Join (Heap.single 1 (.num 0)) pointer (pointer.set 1 (.num 0)) ∧
    ∀ B h, ¬ (model ℕ).mach.ActStep ⟨SEOp.alloc, Val.num 0⟩ pointer B (1 : ℕ) h :=
  Proofs.Temporary.mismatch

theorem both_allocate : ¬ NoAlloc before ∧ ¬ NoAlloc after :=
  ⟨fun h => h.1 rfl, fun h => h.1 rfl⟩

theorem typed :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (before.emb (thr ℕ)) formula.assn Fx.one) :=
  Proofs.Temporary.typed

theorem calculation : ConcurrentSyntax.BasicEq before after :=
  .op_congr (by decide) _ (.refl _) (.op_congr (by decide) _ (.refl _)
    (.trans (by decide) (.slet_beta (by decide) _ _)
      (.app_congr (by decide) (.fst_pair (by decide) _ _) (.refl _))))

theorem simplify (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b keep (before.emb (thr ℕ)) (after.emb (thr ℕ)) formula.assn) ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (after.emb (thr ℕ)) formula.assn Fx.one) :=
  Allocating.rewrite_heap calculation typed

end Silmaril.SSA.RestrictiveExits.Temporary
