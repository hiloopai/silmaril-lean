module

public import Silmaril.SSA.ConcurrentMorphisms.Add.Defs

/-! A split with two state changes and two values used by the continuation. -/

public section

namespace SSA.ConcurrentMorphisms.Add.Proofs

open Nom Ref.ImplementationMaps
open scoped Pointwise Silmaril.SSA.PoolBisimCounter

theorem updates (a : sig.Act) (h : ℕ) : Updates machine a h a.arg (h + a.arg) := by
  intro g w j
  change h + g = w at j
  subst w
  exact ⟨_, Nat.add_right_comm h a.arg g, rfl⟩

theorem equivariant : machine.Equivariant := by
  intro π a w
  change some {Res.mk ∅ (a.arg, w + a.arg)} = some ((π • ·) '' {Res.mk ∅ (a.arg, w + a.arg)})
  rw [Set.image_singleton, Res.smul_mk, Finset.map_empty]
  rfl

theorem noInvent : machine.NoInvent := by
  intro a w O eq o mem
  obtain rfl := Option.some.inj eq
  obtain rfl := Set.mem_singleton_iff.mp mem
  rw [Res.supp_mk, Finset.sdiff_empty]
  exact supp_subset (fun _ _ => rfl)

private theorem fixed_tail (π : FinPerm ℤ) (n x : ℕ) :
    π • (Tree.bind (Tree.op (R := sig.R) (inc n)) fun y => Tree.ret (x + y)) =
      Tree.bind (Tree.op (R := sig.R) (inc n)) fun y => Tree.ret (x + y) := by
  rw [Tree.smul_bind, Tree.smul_op]
  simp only [Tree.smul_ret]
  rfl

theorem natural : Natural (𝔸 := ℤ) code := by
  intro π a
  unfold code
  rw [Tree.smul_bind, Tree.smul_op]
  exact congrArg (Tree.bind (Tree.op (R := sig.R) (inc (a.arg / 2))))
    (funext fun x => (fixed_tail π (a.arg - a.arg / 2) x).symm)

theorem path (a : sig.Act) (h : ℕ) (D : Finset ℤ) :
    Path machine D (code a) h a.arg (h + a.arg) := by
  have known (w : ℕ) : supp (𝔸 := ℤ) w ⊆ D := supp_subset (fun _ _ => rfl)
  let i := a.arg / 2
  let j := a.arg - i
  have sum : i + j = a.arg := Nat.add_sub_of_le (Nat.div_le_self _ _)
  unfold code
  refine .more (known h) (fun π _ z => fixed_tail π j z) (updates (inc i) h)
    (.inr (known _)) ?_
  have st : Updates machine (inc j) (h + i) j (h + a.arg) := by
    rw [← sum, ← Nat.add_assoc]
    exact updates (inc j) (h + i)
  exact .last (known _) (fun π _ y => Tree.smul_ret π _) st (congrArg Tree.ret sum)

theorem post_support (P : sig.Act → Set ℕ) (a : sig.Act) :
    Supports (↑(supp (𝔸 := ℤ) a) : Set ℤ) (post P a) := by
  intro π _
  change (fun z => z) '' post P a = post P a
  exact Set.image_id' _

end SSA.ConcurrentMorphisms.Add.Proofs
