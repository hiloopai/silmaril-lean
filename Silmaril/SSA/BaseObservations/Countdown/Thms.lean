module

public import Silmaril.SSA.BaseObservations.Countdown.Defs
import Silmaril.Proofs.SSA.BaseObservations.Countdown

/-! Silmaril proofs for Neel Krishnaswami's λ_lab with assertions.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseObservations.Countdown

open ExecutionComparison.Choice Nom Machine SepAlg
open scoped Pointwise

/-- The two orders have the same one-round observations on every heap. -/
theorem drain_square (w : W) :
    M.out ((repeatBody ()).bind (hat choose)) w = M.out ((choose ()).bind drain) w :=
  Proofs.drain_square w

/-- Invariant and total simulator triples, support, and the square hold even beside a frame. -/
theorem drain_simulation (g : W) (D : Finset ℕ) (hg : supp g ⊆ D) :
    M.SimHyp repeatBody drain choose (emptyPart Unit) (emptyPart Unit) (emptyPart Count) g D :=
  Proofs.drain_simulation g D hg

/-- The loop of silent returns denotes bottom. -/
theorem repeat_bottom : Tree.dagger repeatBody () = ⊥ :=
  Proofs.repeat_bottom

/-- The first body has one outcome. Without progress of the second body the loops differ. -/
theorem progress_needed (w : W) :
    M.OneOut (repeatBody ()) w ∧ M.Blocked (drain ⟨0⟩) w ∧
      M.out (Tree.dagger repeatBody ()) w = some {none} ∧
      M.out ((choose ()).bind (Tree.dagger drain)) w = some ∅ :=
  Proofs.progress_needed w

/-- After choosing the bound, the remaining rounds are pure. -/
theorem loaded (n : Count) : Tree.dagger load (.inr n) = Tree.ret () :=
  Proofs.loaded n

/-- The tagged countdown terminates from an empty part in every frame. -/
theorem entry_total :
    M.TripleTotal (Tree.dagger load (.inl ())) {emp} (emptyPart Unit) :=
  Proofs.entry_total

/-- The actual back edges of the tagged countdown form a well-founded relation. -/
theorem wellFounded_back (w : W) : WellFounded (Back w) :=
  Proofs.wellFounded_back w

/-- No natural-valued ranking of those edges exists even at a single fixed heap. -/
theorem no_natural_variant (w : W) :
    ¬ ∃ rank : Phase → ℕ, ∀ y x, Back w y x → rank y < rank x :=
  Proofs.no_natural_variant w

/-- If the simulator discards all runs, even two pure deterministic bodies can give a false simulation. -/
theorem discarded_simulation (w : W) :
    let m : Unit → Tree S.R Count := fun _ => stop
    M.out ((repeatBody ()).bind (hat m)) w = M.out (stop.bind down) w ∧
      M.out (Tree.dagger repeatBody ()) w ≠ M.out (stop.bind (Tree.dagger down)) w :=
  Proofs.discarded_simulation w

/-- A natural rank suffices on a well-founded transition system with at most one successor. -/
theorem deterministic_variant {X : Type} (R : X → X → Prop) (hf : WellFounded R)
    (hu : ∀ x y z, R y x → R z x → y = z) :
    ∃ rank : X → ℕ, ∀ y x, R y x → rank y < rank x :=
  Proofs.deterministic_variant R hf hu

/-- Without decrease the unfolding test accepts every candidate,
including immediate return, whose observation differs from bottom. -/
theorem repeat_unfold (u : Unit → Tree S.R Unit) :
    (repeatBody ()).bind (Sum.elim Tree.ret u) = u () := by
  rw [repeatBody, Tree.ret_bind]
  rfl

end SSA.BaseObservations.Countdown
