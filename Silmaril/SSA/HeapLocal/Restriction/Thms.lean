module

public import Silmaril.SSA.HeapLocal.Restriction.Defs

import Silmaril.Proofs.SSA.HeapLocal.Restriction

public section

namespace Silmaril.SSA.HeapLocal.Out

open _root_.SSA _root_.SSA.Nom

variable {𝔸 X Y Z : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {s t B D : Finset 𝔸} {f f' : X → Out 𝔸 Y} {g : Y → Out 𝔸 Z}

/-- Any fresh representative and any support of the continuation give the same result. -/
theorem bind_ok (hf : FunSupports (↑s : Set 𝔸) f) (hB : Disjoint B s) (x : X) :
    bind (ok B x) f = hide B (f x) :=
  Proofs.bind_ok hf hB x

theorem bind_hide (hf : FunSupports (↑s : Set 𝔸) f) (hB : Disjoint B s) (o : Out 𝔸 X) :
    bind (hide B o) f = hide B (bind o f) :=
  Proofs.bind_hide hf hB o

theorem bind_smul (hf : FsFun 𝔸 f) (hf' : FsFun 𝔸 f') (π : FinPerm 𝔸)
    (h : ∀ x, π • f x = f' (π • x)) (o : Out 𝔸 X) :
    π • bind o f = bind (π • o) f' :=
  Proofs.bind_smul hf hf' π h o

theorem supports_bind (hf : FunSupports (↑s : Set 𝔸) f) (hg : FunSupports (↑t : Set 𝔸) g) :
    FunSupports (↑(s ∪ t) : Set 𝔸) (fun x => bind (f x) g) :=
  Proofs.supports_bind hf hg

theorem bind_assoc (hf : FsFun 𝔸 f) (hg : FsFun 𝔸 g) (o : Out 𝔸 X) :
    bind (bind o f) g = bind o (fun x => bind (f x) g) :=
  Proofs.bind_assoc hf hg o

theorem equivariant_bind_ok (hf : ∀ (π : FinPerm 𝔸) x, π • f x = f (π • x)) (B : Finset 𝔸) (x : X) :
    bind (ok B x) f = hide B (f x) :=
  bind_ok (s := ∅) (fun π _ => hf π) (Finset.disjoint_empty_right _) x

@[simp] theorem pure_bind (hf : FsFun 𝔸 f) (x : X) : bind (ok ∅ x) f = f x := by
  obtain ⟨s, hs⟩ := hf
  rw [bind_ok hs (Finset.disjoint_empty_left _), hide_empty]

@[simp] theorem bind_pure (o : Out 𝔸 X) : bind o (ok ∅) = o := by
  rcases fresh o ∅ with rfl | ⟨B, x, rfl, _⟩
  · rfl
  · rw [equivariant_bind_ok (by simp), hide_ok, Finset.union_empty]

end Silmaril.SSA.HeapLocal.Out
