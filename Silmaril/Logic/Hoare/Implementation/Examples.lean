module

public import Silmaril.Logic.Hoare.Implementation.Object
import Silmaril.Proofs.Logic.Hoare.Implementation.Examples

@[expose] public section

namespace Silmaril.Logic.Hoare.Implementation.Example

open Typed Fragment

theorem installed (f : Single) : Selects f (install f) := rfl

/-- Implement the specification by a single function. -/
def assemble : Transport.Refinement spec.logic objects.logic :=
  ofSelector spec objects (Selection.plain add) Prod.fst (fun x y b => y = (b, x.2)) add_sim

/-- A verified selector can choose a different table and slot for each function. -/
def place (pick : Single → Selected) (ok : ∀ f, Selects f (pick f)) :
    Transport.Refinement objects.logic images.logic :=
  ofSelector objects images (Selection.plain pick) Prod.fst (fun x y b => y = (b, x.2))
    (fun f => selected_sim (ok f))

/-- Compose the two arrows in the existing category of typed logics. -/
def implementation := assemble.comp (place install installed)

theorem implementation_pre (p : Set Nat) (x : State) :
    x ∈ (show Set State from implementation.pre (i := ()) p) ↔ x.1.1 ∈ p :=
  Iff.rfl

/-- Composing the logic maps retains both frame checks. -/
theorem implementation_post (q : Nat → Nat → Prop) (x y : State) :
    implementation.post (i := ()) (o := ()) q x y ↔
      q x.1.1 y.1.1 ∧ y.1.2 = x.1.2 ∧ y.2 = x.2 := by
  change (saved _ _ _).accepts x.1 (fun b => (saved _ _ _).accepts x.1.1 (q x.1.1) x.1 b) x y ↔ _
  rw [saved_accepts, saved_accepts, and_assoc]

/-- The containing table can have arbitrary other functions. -/
theorem selected_total {n : Nat} {g : Selected} (ok : Selects (add n) g) :
    Plain.TotalCorrectness (Plain.logicFor Selected images) Set.univ g (contract n) :=
  Proofs.selected_total ok

/-- The same single functions can use the image logic directly,
with contracts on the larger state space. -/
abbrev viaImage := (Selection.plain install).logic images.logic

theorem installed_wp (n : Nat) :
    (Set.univ : Set State) ≤ Plain.wp viaImage (add n) (contract n) :=
  total_iff_le_wp.mp (show Plain.TotalCorrectness viaImage Set.univ (add n) (contract n)
    from selected_total (installed (add n)))

/-- An invalid ordinal faults even when the postcondition is true. -/
theorem missing {g : Selected} (miss : g.image[g.index]? = none) {p : Set State}
    (hne : p.Nonempty) (q : State → State → Prop) :
    ¬ Plain.PartialCorrectness images.logic p g q :=
  Proofs.missing miss hne q

theorem loop_fails_total (q : Registers → Registers → Prop) :
    Plain.PartialCorrectness objects.logic Set.univ spins q ∧
      ¬ Plain.TotalCorrectness objects.logic Set.univ spins q :=
  ⟨fun _ _ => (Behavior.all_spin ..).mpr True.intro,
    fun h => (Behavior.all_spin ..).mp (h.must (0, 0) (Set.mem_univ _))⟩

theorem clobber_result :
    Plain.TotalCorrectness objects.logic Set.univ clobber (fun x y => y.1 = x.1) :=
  Execution.total_iff.mpr fun _ _ => (Behavior.all_done ..).mpr rfl

/-- The numerical result alone cannot justify the register representation. -/
theorem clobber_fails_frame : ¬ Simulation regs (spec.run 0) (objects.run clobber) :=
  Proofs.clobber_fails_frame

end Silmaril.Logic.Hoare.Implementation.Example
