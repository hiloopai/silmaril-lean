module

public import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Inputs.Rows

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Proofs
open Core Elaboration Development
open Lem.Standard.Denotation.Whole (input_iff inputLaw)
open Reconstruction.Whole (Installation)
variable {w v : World} {e : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {k : Elaboration.Key} {t : Surface.Target} {P : InstallPolicy}
    (x : Installation (Curried.all t) e s d pub)

theorem runtime_iff : meaning t x (runtime v) ↔ Curried.Matches t x := by
  constructor
  · rintro (⟨a | a, _⟩ | ⟨a, _⟩)
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr a)
  · rintro (a | a | a)
    · exact .inl ⟨.inl a, rfl, runtime_reduct e⟩
    · exact .inl ⟨.inr a, rfl, runtime_reduct e⟩
    · refine .inr ⟨a, fun _ h => ?_⟩
      rw [runtime_reduct e]
      exact designated h

private theorem rows_of_added (hx : Curried.Matches t x) (add : Added w v.frame e.hom k) :
    Curried.RowAligned t x := by
  obtain ⟨old, body, _⟩ := add
  rcases hx with a | a | a
  · cases a with
    | group js _ prior _ _ _ out =>
      have free : w.frame.lookup k = none := old
      rw [← prior] at free
      rw [out] at body
      cases body.symm.trans (no_batch _ _ free)
  · cases a with
    | ranked r _ cert =>
      obtain ⟨_, out⟩ := cert
      rw [out] at body
      cases body.symm.trans (no_batch _ _ old)
  · exact a

theorem added_inputs {ts b} (src : d.val = .value (.recursive ts [b]))
    (add : Added w v.frame e.hom (s.key (Source.name b))) (hx : Curried.Matches t x) :
    inputLaw P (meaning t) x := by
  refine (input_iff x).mpr fun C N ok => .inr ⟨rows_of_added x hx add, ?_⟩
  intro _ _ _ _ _ _ _ hd h
  cases List.singleton_inj.mp (Surface.ValueDef.recursive.inj (Surface.DeclNode.value.inj (src.symm.trans hd))).2
  exact recompute h e.hom N add (saved add.1 ok)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Proofs
