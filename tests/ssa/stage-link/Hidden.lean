module

import Silmaril.SSA.StageLink.Fresh.Thms
import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Defs
import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms

/-! Neel Krishnaswami's example of a name visible to a round and invisible to
its loop, with an independent test that freshening really needs extra names. -/

namespace SSA.Pool.StageLink.Examples
open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section

abbrev R := Part ℕ (Heap ℕ) Unit
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ
abbrev Code (X : Type) := Tree (thrSigF ℕ Unit (heapSig ℕ)).R X

-- Two copies of the name set represent the two phases.
def body : ℕ ⊕ ℕ → Code (Unit ⊕ (ℕ ⊕ ℕ))
  | .inl a => .ret (.inr (.inr a))
  | .inr _ => .ret (.inl ())

def forget (_ : ℕ ⊕ ℕ) : Unit := ()

theorem exits (x : ℕ ⊕ ℕ) : Tree.dagger body x = Tree.ret () := by
  have final : ∀ a : ℕ, Tree.dagger body (.inr a) = Tree.ret () := by
    intro a
    rw [Tree.dagger_fix, body, Tree.ret_bind]
    rfl
  cases x with
  | inl a => exact (Tree.dagger_of_silent_step (x₁ := .inr a) rfl).trans (final a)
  | inr a => exact final a

/-- Supporting the whole loop is strictly weaker than supporting its first round. -/
theorem hidden (a : ℕ) :
    Supports (↑(∅ : Finset ℕ) : Set ℕ) (Tree.dagger body (.inl a)) ∧
    ¬ Supports (↑(∅ : Finset ℕ) : Set ℕ) (body (.inl a)) := by
  rw [exits, body, Tree.supports_ret_iff, Tree.supports_ret_iff]
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  have ha : Supports (↑(∅ : Finset ℕ) : Set ℕ) a :=
    fun π hπ => Sum.inr.inj (Sum.inr.inj (h π hπ))
  exact Finset.notMem_empty a (mem_of_supports_name ha)

theorem positive (k : ℕ) : Tree.go (Tree.rounds body (k + 1)) = Tree.go body :=
  Tree.go_rounds body (Nat.zero_lt_succ _)

theorem emptyFails : Tree.go (Tree.rounds body 0) ≠ Tree.go body := by
  intro h
  have bad := (Tree.go_rounds_zero_iff body).mp h (.inl 0)
  rw [exits] at bad
  exact Tree.bot_ne_ret () bad.symm

/-- Every avoidance set works, but no representative can have empty support. -/
theorem freshNonempty (av : Finset ℕ) :
    ∃ (x : ℕ ⊕ ℕ) (j : Finset ℕ), j.Nonempty ∧ Disjoint j av ∧
      Supports (↑j : Set ℕ) x ∧ forget x = () ∧ Tree.dagger body x = Tree.ret () := by
  let G : Finset ℕ := ∅
  let J₀ : Set ((ℕ ⊕ ℕ) × R) := Set.univ
  have hc : FunSupports (↑G : Set ℕ) body := by
    intro π _ x
    cases x <;> rw [body, Tree.smul_ret] <;> rfl
  have ht : FunSupports (↑G : Set ℕ) forget := fun _ _ _ => rfl
  have hj : Supports (↑G : Set ℕ) J₀ := fun _ _ => Set.smul_set_univ
  have h : Rs G (Machine.namesPost J₀) body forget (.inr ()) emp (Tree.ret ()) :=
    (Rs.iff_exact hc ht hj).mpr
      ⟨.inr (.inl 0), Jr.namesPost_iff.mpr True.intro, rfl, (exits _).symm⟩
  obtain ⟨z, j, hd, _, hs, _, he, hu⟩ :=
    (Rs.fresh_iff hc ht hj (D := G) subset_rfl (by rw [supp_emp])).mpr
      ⟨h, fun _ _ => rfl, Tree.supports_ret_iff.mpr (fun _ _ => rfl)⟩ av
  cases z with
  | inl y => cases he
  | inr x =>
    simp only [G, Finset.empty_union] at hs
    have hx : Supports (↑j : Set ℕ) x := fun π hπ => Sum.inr.inj (hs π hπ)
    refine ⟨x, j, ?_, hd.mono_right Finset.subset_union_left, hx, Sum.inr.inj he, hu.symm⟩
    cases x with
    | inl a => exact ⟨a, mem_of_supports_name (fun π hπ => Sum.inl.inj (hx π hπ))⟩
    | inr a => exact ⟨a, mem_of_supports_name (fun π hπ => Sum.inr.inj (hx π hπ))⟩

-- Monotonicity of the indexed invariant does not ensure equivariance.
def firstOnly : Set (ℕ × R) := {v | v.1 = 0}

theorem monotoneNotEquivariant :
    Monotone (Machine.namesPost firstOnly) ∧
    ¬ (∀ π : FinPerm ℕ, (∀ a ∈ (∅ : Finset ℕ), π a = a) → ∀ (z : Unit ⊕ ℕ) p,
      Jr ∅ (Machine.namesPost firstOnly) z p → Jr ∅ (Machine.namesPost firstOnly) (π • z) (π • p)) := by
  refine ⟨fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩, fun he => ?_⟩
  have support := (Jr.smul_iff (Y := Unit)).mp he
  have h : Supports (↑(∅ : Finset ℕ) : Set ℕ) (0 : ℕ) := by
    intro π fix
    exact support.smul_mem fix (show ((0 : ℕ), (emp : R)) ∈ firstOnly from rfl)
  exact Finset.notMem_empty _ (mem_of_supports_name h)

-- The value reader may not exist. Even when it does, it can give the wrong tree.
theorem noReader : ¬ Nonempty (Empty ⊕ Unit → Empty) :=
  fun ⟨read⟩ => (read (.inr ())).elim

def repeatState (a : Unit) : Code (Unit ⊕ Unit) := Tree.ret (.inr a)

/-- Literal tree equality fails even with an inhabited exit type. This is
a returning tree, with no assumption that a valid child may return. -/
theorem wrongTree (read : Unit ⊕ Unit → Unit) :
    let child : Code (Unit ⊕ Unit) := Tree.ret (.inr ())
    Tree.bind child (Tree.go repeatState) ≠ Tree.bind child (fun x => Tree.ret (read x)) := by
  dsimp only
  rw [Tree.ret_bind, Tree.ret_bind]
  have bottom : Tree.dagger repeatState () = ⊥ := Tree.dagger_batch_zero repeatState ()
  change Tree.dagger repeatState () ≠ _
  rw [bottom]
  exact Tree.bot_ne_ret _

end
end SSA.Pool.StageLink.Examples
