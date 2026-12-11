module
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
open Core Elaboration Library.Lists
variable {w : World} {s : Scope} {b : Source.Binding}

theorem syntaxOf (h : Unfoldr.accepts s (.value (.recursive .all [b]))) : Nonempty (Syntax s b) := by
  simp only [Unfoldr.accepts, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨site, hc⟩, shown⟩, _⟩, _⟩ := h
  unfold Unfoldr.clauses at hc
  split at hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rename_i eq
    cases eq
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨name, pf⟩, px⟩, f⟩, x⟩, just⟩, py⟩, pz⟩, y⟩, self⟩, nextF⟩, nextX⟩, nothing⟩
    simp only [Unfoldr.selected, name, beq_iff_eq] at site
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, rfl, rfl, name, pf, px⟩,
      ⟨_, _, _, _, _, _, _, rfl, just, nothing, py, pz⟩, rfl, rfl, rfl, rfl, rfl,
      ⟨f, x, y, self, nextF, nextX⟩, site, shown⟩
  · contradiction

theorem header (h : Unfoldr.accepts s (.value (.recursive .all [b]))) (cl : Unfoldr.ConsLaw w.frame) :
    ∃ z : Header w s b, ∀ δ, w.runtime _ z.sym δ = List.cons := by
  obtain ⟨src⟩ := syntaxOf h
  obtain ⟨c, found, law⟩ := cl
  simp only [Unfoldr.accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨_, visible⟩, eq⟩ := h
  obtain ⟨⟨ps, t⟩, pending, sig⟩ := Option.map_eq_some_iff.mp eq
  have len : ps.length = 2 := congrArg Scheme.arity sig
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp len
  have same : t = ty := eq_of_heq (Scheme.mk.inj sig).2
  subst t
  exact ⟨⟨src, x, y, pending, c, visible, found⟩, law⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
