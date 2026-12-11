module

public import Silmaril.Logic.Isabelle.Logics.LK.Agreement.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK.Agreement.Boolean

/-! # Full LK agrees with native natural deduction on closed Boolean sequents -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK.Agreement

variable {g : List Sentence} {p : Sentence}

theorem countermodel (hg : ∀ a ∈ g, Propositional a) (hp : Propositional p) (hn : ¬ ND g p) :
    ∃ m, ¬ sat m (translated g p) :=
  Proofs.Logic.Isabelle.Logics.LK.Agreement.countermodel hg hp hn

theorem nd_of_lk (hg : ∀ a ∈ g, Propositional a) (hp : Propositional p)
    (d : system.derives [] (translated g p)) : ND g p := by
  by_contra hn
  obtain ⟨m, h⟩ := countermodel hg hp hn
  exact h (Consequence.DerivationSystem.derives_soundFor locallySound _ _ d m (by simp [Consequence.listSat]))

theorem nd_iff_lk0 (hg : ∀ a ∈ g, Propositional a) (hp : Propositional p) :
    ND g p ↔ LK0.FirstOrder.system.derives [] (translated g p) :=
  ⟨fun d => LK0.of_nd d, fun d => nd_of_lk hg hp (of_lk0 d)⟩

theorem nd_iff_lk (hg : ∀ a ∈ g, Propositional a) (hp : Propositional p) :
    ND g p ↔ system.derives [] (translated g p) :=
  ⟨fun d => of_lk0 (LK0.of_nd d), nd_of_lk hg hp⟩

/-- Only the end sequent is restricted. The intervening Pure derivation is arbitrary. -/
theorem nd_iff_pure (hg : ∀ a ∈ g, Propositional a) (hp : Propositional p) :
    ND g p ↔ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (translated g p)) :=
  (nd_iff_lk hg hp).trans (Ground.derives_empty_iff system code _)

end Silmaril.Logic.Isabelle.Logics.LK.Agreement
