module

public import Silmaril.Proofs.SSA.PoolNames.Exits

/-! Obtain the unused lock by an actual pool step from an empty table. -/

@[expose] public section
namespace SSA.PoolNames.Proofs

open Nom Machine
universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {w v : W} {B : Finset 𝔸} {x : 𝔸}

omit [Infinite 𝔸] in
private theorem thread_support :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (Tree.node lock fun _ => allocate 𝔸 S) := by
  rw [Tree.node_eq_bind]
  have t : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (fun _ : 𝔸 => allocate 𝔸 S) :=
    fun π h _ => allocate_support π h
  change Supports _ ((allocate 𝔸 S).bind fun _ => allocate 𝔸 S)
  simpa only [Set.union_self] using Tree.supports_bind (allocate_support (S := S)) t

omit [Infinite 𝔸] in
private theorem start :
    (twice 𝔸 S).tree Thr.main = some (Tree.node lock fun _ => allocate 𝔸 S) :=
  St.tree_init_main ⟨_, thread_support⟩

private theorem initial_support : supp (𝔸 := 𝔸) (twice 𝔸 S) = ∅ := by
  apply Finset.subset_empty.mp
  apply supp_subset
  apply St.supports_of
  · have j := Option.some.inj (start (𝔸 := 𝔸) (S := S))
    exact j.symm ▸ thread_support
  · intro _ _ h; cases h
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _

theorem first (M : Machine 𝔸 S W) (h : x ∉ supp w) :
    PoolStep M (twice 𝔸 S) w {x} (unused 𝔸 S x) w :=
  .newlock (κ := fun _ => allocate 𝔸 S) start (by rw [initial_support]; exact Finset.notMem_empty _) h

theorem pool_card (h : PoolExits M (twice 𝔸 S) w B x v) : B.card = 2 := by
  obtain ⟨a, D, _, _, rfl, r⟩ := peel start rfl h
  change PoolExits M (unused 𝔸 S a) w D x v at r
  obtain ⟨rfl, _, _, s⟩ := pool_iff.mp r
  have j : x ≠ a := fun k => s (k ▸ Finset.mem_insert_self ..)
  simp [Finset.singleton_union, Ne.symm j]

theorem initial_collision (M : Machine 𝔸 S W) (h : x ∉ supp w) :
    M.withSched.Exits (run (twice 𝔸 S)) w {x} x w ∧
      ¬ PoolExits M (twice 𝔸 S) w {x} x w := by
  constructor
  · have k := (first M h).exits_body
    have j := k.bind resume_fs (Finset.disjoint_empty_right _) (collision M h).1
    rw [run_eq]
    simpa only [Finset.union_self] using j
  · intro r
    simpa using pool_card r

end SSA.PoolNames.Proofs
