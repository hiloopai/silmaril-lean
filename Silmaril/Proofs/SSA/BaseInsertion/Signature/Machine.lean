module

public import Silmaril.SSA.BaseInsertion.Signature.Defs

/-! # Action validity in the expanded nominal heap -/

public section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref

variable {N : Type} [DecidableEq N] [Infinite N]

theorem equivariant : (machine N).Equivariant :=
  fun π a w => Std.equivariant π ⟨a.kind.impl, a.arg⟩ w

theorem noInvent : (machine N).NoInvent := by
  rintro ⟨f, x⟩ w O h o ho
  let a : (Std.asig N).Act := ⟨f.impl, x⟩
  have hs := Std.noInvent a w O h o ho
  apply hs.trans
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  apply supp_subset
  intro π hp
  have he := supp_supports (𝔸 := N) (⟨f, x⟩ : (actSigOf sig (Std.base N)).Act) π hp
  exact congrArg (fun y : (actSigOf sig (Std.base N)).Act => (⟨y.kind.impl, y.arg⟩ : (Std.asig N).Act)) he

theorem valid (f : Op) : ((specs N).sp f).Valid ((specs N).fresh f) := by
  cases f with
  | builtin g => exact Std.specs_valid g
  | reserve => exact BaseStructure.Weakening.specs_valid N .alloc

theorem sound {j : Judg (model N) (effects N)} (h : Der (specs N) (effects N) j) : j.Valid :=
  Der.sound (Sg := specs N) equivariant noInvent Heap.w1 Std.w2 valid (fun _ _ _ _ h => h.elim) h

end SSA.BaseInsertion.Signature.Proofs
