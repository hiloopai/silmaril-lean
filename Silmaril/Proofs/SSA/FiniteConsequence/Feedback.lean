module

public import Silmaril.SSA.FiniteConsequence.Iteration
import Silmaril.Proofs.SSA.FiniteConsequence.Reach

/-! # Flattening two nested loops and reindexing parameters -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open _root_.SSA.TypeModel Silmaril.SSA.FiniteConsequence Arrow

universe u
variable {D E A B : Type u}

theorem reidx_iter (u : E → D) (g : Arrow (D × A) (B ⊕ A)) :
    reidx (fun p : E × A => (u p.1, p.2)) g.iter =
      (reidx (fun p : E × A => (u p.1, p.2)) g).iter := by
  apply Arrow.ext (Rel.iter_reidx u g.ret)
  intro X
  have eq := reachable_image (r := fun p => g.ret (u p.1, p.2)) (s := g.ret) u Prod.snd
    (fun _ _ _ => by simp) X
  exact iff_of_eq (congrArg g.small eq.symm)

variable (r : D × A → Set ((B ⊕ A) ⊕ A))

private def flat := Rel.bind r (Rel.pure fun p => Rel.codiag p.2)

private theorem flat_edge (p : D × A) (a : A) :
    Sum.inr a ∈ flat r p ↔ Sum.inr a ∈ r p ∨ Sum.inl (Sum.inr a) ∈ r p := by
  constructor
  · rintro ⟨(b | c), h, eq⟩
    · exact .inr (eq ▸ h)
    · cases eq; exact .inl h
  · rintro (h | h)
    · exact ⟨.inr a, h, rfl⟩
    · exact ⟨.inl (.inr a), h, rfl⟩

private theorem flatten_run {d : D} {a b : A} {X : Set (D × A)}
    (run : Rel.Run r d a (.inr b)) (v : Visits (flat r) X d a) : Visits (flat r) X d b := by
  have h := run_to run (Visits.start (X := reachable (flat r) X) v)
  obtain ⟨z, hz, t⟩ := h
  have vz := visits_closed hz (Visits (flat r) X d) (fun _ s => s)
    (fun _ _ s e => s.more ((flat_edge r _ _).mpr (.inl e)))
  exact vz.more ((flat_edge r _ _).mpr (.inr t))

private theorem nested (X : Set (D × A)) :
    reachable r (reachable (Rel.iter r) X) = reachable (flat r) X := by
  ext ⟨d, a⟩
  constructor
  · intro v
    refine visits_closed v (Visits (flat r) X d) ?_
      (fun _ _ s e => s.more ((flat_edge r _ _).mpr (.inl e)))
    exact fun _ h => visits_closed h (Visits (flat r) X d) (fun _ s => .start s)
      (fun _ _ s e => flatten_run r e s)
  · intro v
    refine visits_closed v (Visits r (reachable (Rel.iter r) X) d) (fun _ s => .start (.start s)) ?_
    intro b c h e
    rcases (flat_edge r _ _).mp e with t | t
    · exact h.more t
    · obtain ⟨_, hz, run⟩ := run_from h (.done t)
      exact .start (Visits.more hz run)

theorem iter_codiag (g : Arrow (D × A) ((B ⊕ A) ⊕ A)) :
    g.iter.iter = (g.bind (Arrow.pure fun p => Rel.codiag p.2)).iter := by
  apply Arrow.ext (Rel.iter_codiag g.ret)
  intro X
  change g.small (reachable g.ret (reachable (Rel.iter g.ret) X)) ↔
    g.small (reachable (flat g.ret) X) ∧ True
  rw [nested, and_true]

end Silmaril.Proofs.SSA.FiniteConsequence
