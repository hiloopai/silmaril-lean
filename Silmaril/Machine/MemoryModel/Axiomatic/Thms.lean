module

public import Silmaril.Machine.MemoryModel.Axiomatic.Defs

/-!
# Theorems for finite C11-style execution graphs

The rank lemmas prove exact `Relation.TransGen` acyclicity for finite concrete graphs.  The
store-buffering graph is an RC11 witness, while the same graph cannot have an SC order.
-/

@[expose] public section

namespace Silmaril.Machine.MemoryModel.Axiomatic

namespace Rel

variable {α : Type}

/-- A transitive closure strictly increases any rank that increases on base edges. -/
theorem transGen_rank {r : PRel α} (rank : α → Nat)
    (h : ∀ a b, r a b → rank a < rank b) :
    ∀ {a b}, Relation.TransGen r a b → rank a < rank b := by
  intro a b hp
  induction hp with
  | single hab => exact h _ _ hab
  | tail hab hbc ih => exact Nat.lt_trans ih (h _ _ hbc)

/-- Exact acyclicity for a closure of base edges combined with extra edges. -/
theorem acyclic_transGen_union {r s : PRel α} (rank : α → Nat)
    (hr : ∀ a b, r a b → rank a < rank b)
    (hs : ∀ a b, s a b → rank a < rank b) :
    Acyclic (fun a b => Relation.TransGen r a b ∨ s a b) := by
  intro a hp
  have hstep : ∀ x y, Relation.TransGen r x y ∨ s x y → rank x < rank y := by
    intro x y hxy
    exact hxy.elim (transGen_rank rank hr) (hs x y)
  have hpath : ∀ {x y}, Relation.TransGen
      (fun a b => Relation.TransGen r a b ∨ s a b) x y → rank x < rank y := by
    intro x y hxy
    exact transGen_rank rank hstep hxy
  exact Nat.lt_irrefl _ (hpath hp)

end Rel

namespace Graph

variable {n : Nat}

/-- Rank conditions discharge the exact transitive-closure checks of the RC11 fragment. -/
theorem rc11_of_rank (g : Graph n) (w : Witness g)
    (rankNoThinAir rankCoherence : Fin n → Nat)
    (hpo : ∀ a b, g.hbBase a b = true → rankNoThinAir a < rankNoThinAir b)
    (hrf : ∀ a b, g.rf a b = true → rankNoThinAir a < rankNoThinAir b)
    (hfr : ∀ a b, w.fr a b = true → rankCoherence a < rankCoherence b)
    (hco : ∀ a b, g.co a b = true → rankCoherence a < rankCoherence b)
    (hhbLoc : ∀ a b, g.hbLoc a b → rankCoherence a < rankCoherence b)
    (hwf : g.wellFormed w = true) : g.rc11 w := by
  refine ⟨hwf, ?_, ?_⟩
  · apply Rel.acyclic_transGen_union rankNoThinAir hpo hrf
  · apply Rel.acyclic_of_rank rankCoherence
    intro a b hab
    rcases hab with hhb | hfrEdge | hcoEdge
    · exact hhbLoc a b hhb
    · exact hfr a b hfrEdge
    · exact hco a b hcoEdge

end Graph

end Silmaril.Machine.MemoryModel.Axiomatic
