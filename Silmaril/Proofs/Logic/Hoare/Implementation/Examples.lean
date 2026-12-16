module

public import Silmaril.Logic.Hoare.Implementation.Object

public section

namespace Silmaril.Logic.Hoare.Implementation.Example.Proofs

open Typed Fragment

theorem selected_total {n : Nat} {g : Selected} (ok : Selects (add n) g) :
    Plain.TotalCorrectness (Plain.logicFor Selected images) Set.univ g (contract n) := by
  have sim := (add_sim n).comp (selected_sim ok)
  have mapped := sim.mapTotal (M := spec) (N := images) (i := ()) (j := ()) (o := ()) (k := ())
    (c := n) (d := g) (spec_total n)
  apply Execution.total_iff.mpr
  intro x _
  have e : (chain regs memory).entry x.1.1 x := ⟨x.1, rfl, rfl⟩
  have hx := Execution.total_iff.mp mapped x ⟨x.1.1, e, Set.mem_univ _⟩
  refine Behavior.all_mono _ _ _ ?_ hx
  intro y hy
  obtain ⟨⟨b, db⟩, all⟩ := hy x.1.1 e (Set.mem_univ _)
  have val := all b db
  rcases db with ⟨_, _, _, rfl, rfl, rfl⟩
  exact ⟨val, rfl, rfl⟩

theorem missing {g : Selected} (miss : g.image[g.index]? = none) {p : Set State}
    (hne : p.Nonempty) (q : State → State → Prop) :
    ¬ Plain.PartialCorrectness images.logic p g q := by
  rintro h
  obtain ⟨x, hx⟩ := hne
  have v : (images.run g x).all False True (q x) := h x hx
  simp only [images, Execution.run, Execution.plain, miss, Behavior.all_trap] at v

theorem clobber_fails_frame : ¬ Simulation regs (spec.run 0) (objects.run clobber) := by
  intro h
  obtain ⟨⟨b, e⟩, _⟩ := h.returns (a := 0) (x := (0, 1)) rfl
    (y := (0, 0)) (Elgot.Nondet.mem_pure _)
  have : 0 = 1 := congrArg Prod.snd e
  cases this

end Silmaril.Logic.Hoare.Implementation.Example.Proofs
