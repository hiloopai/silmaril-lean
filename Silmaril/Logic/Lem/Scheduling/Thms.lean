module

public import Silmaril.Logic.Lem.Scheduling.Defs
import Silmaril.Proofs.Logic.Lem.Scheduling.Graph
import Silmaril.Proofs.Logic.Lem.Scheduling.Priority
import Silmaril.Proofs.Logic.Lem.Scheduling.Validation
import Silmaril.Proofs.Logic.Lem.Scheduling.Build

/-! # Completeness of scheduling over a supplied batch of Lem files -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling
open Surface (File)

variable {seen : List String} {xs ys order : List File} {f : File} {reg : Registry}

/-- Lookup-based readiness depends only on the registered names. -/
theorem ready_iff : Ready reg f ↔ List.Subset (dependencies f) (reg.map Prod.fst) := Proofs.ready

theorem validateAgainst_iff : validateAgainst reg xs = .ok () ↔ Closed (reg.map Prod.fst) xs :=
  Proofs.validate

theorem Closed.perm (h : Closed seen xs) (p : xs.Perm ys) : Closed seen ys :=
  Proofs.closed_perm h p

theorem Acyclic.subset (h : Acyclic xs) (s : List.Subset ys xs) : Acyclic ys :=
  Proofs.acyclic_subset h s

/-- Existence of any legal order is independent of the order of the inputs. -/
theorem ordered_permutation_iff :
    (∃ order, xs.Perm order ∧ Ordered seen order) ↔ Closed seen xs ∧ Acyclic xs :=
  Proofs.permutation_iff

/-- The old first-ready policy is independently available. -/
theorem pickReady_iff (p : Pick reg xs) :
    pickReady reg xs = some p ↔ First (reg.map Prod.fst) xs p.file p.rest :=
  ⟨Proofs.first_of_pick, fun h => by
    obtain ⟨q, hq, ef, er⟩ := Proofs.pick_of_first h
    cases p; cases q; cases ef; cases er; exact hq⟩

theorem missing_iff {x : String} : missing reg f = some x ↔ Least (reg.map Prod.fst) f x :=
  Proofs.missing_iff

/-- Search checks the head and promotes the least unsupplied root recursively. -/
theorem pick_iff (p : Pick reg xs) :
    pick reg xs = some p ↔ Next (reg.map Prod.fst) xs p.file p.rest :=
  ⟨Proofs.of_pull, fun h => by
    obtain ⟨q, hq, ef, er⟩ := Proofs.pick_of_next h
    cases p; cases q; cases ef; cases er; exact hq⟩

/-- Promotions always move strictly earlier in any legal order. The
one-based position of the queue head already suffices as a budget. -/
theorem pull_complete {pre post : List File} {n : Nat}
    (ordered : Ordered (reg.map Prod.fst) (pre ++ f :: post))
    (perm : (f :: xs).Perm (pre ++ f :: post)) (fuel : pre.length < n) :
    (pull reg n (f :: xs)).isSome := by
  have nd := (ordered_permutation_iff.mp ⟨_, perm, ordered⟩).1.distinct
  obtain ⟨_, _, take⟩ := Proofs.pull_bound ordered perm nd fuel
  obtain ⟨_, eq, _⟩ := Proofs.pull_of take; rw [eq]; rfl

theorem Schedule.perm (s : Schedule seen xs order) : xs.Perm order :=
  (Proofs.schedule_ordered s).1

theorem Schedule.ordered (s : Schedule seen xs order) : Ordered seen order :=
  (Proofs.schedule_ordered s).2

theorem Schedule.unique (s : Schedule seen xs order) (s' : Schedule seen xs ys) : order = ys :=
  Proofs.schedule_unique s s'

/-- Supplying a legal order fixes the tie-breaking decisions. -/
theorem Schedule.of_ordered (h : Ordered seen xs) : Schedule seen xs xs :=
  Proofs.schedule_self h

theorem schedule_iff : (∃ order, Schedule seen xs order) ↔ Closed seen xs ∧ Acyclic xs :=
  ⟨fun ⟨_, s⟩ => ordered_permutation_iff.mp ⟨_, s.perm, s.ordered⟩,
    fun ⟨c, h⟩ => Proofs.schedule_exists c h⟩

/-- Failure to pick from a validated nonempty batch witnesses a genuine cycle. -/
theorem cycle_of_blocked (hv : validateAgainst reg xs = .ok ()) (ne : xs ≠ [])
    (blocked : pick reg xs = none) : ¬ Acyclic xs := by
  intro h
  obtain ⟨_, _, a⟩ := Proofs.progress (validateAgainst_iff.mp hv) h ne
  obtain ⟨_, hp, _⟩ := Proofs.pick_of_next a; rw [blocked] at hp; cases hp

variable {t : Surface.Target} {w : World} {hooks : Hooks w.rules w.types} {n : Nat}

/-- The recursive chain itself can fail only while elaborating an individual file. -/
theorem Schedule.chain (s : Schedule (reg.map Prod.fst) xs order) (enough : xs.length ≤ n) :
    match buildChain t reg w hooks n xs with
    | .ok b => b.order = order
    | .error err => FileError t reg w hooks order err := by
  have h := Proofs.chain_classify (t := t) (hooks := hooks) s (s.perm.length_eq ▸ enough)
  cases eq : buildChain t reg w hooks n xs <;> rw [eq] at h <;> exact h

/-- One unit of file fuel per input suffices. Every remaining error is
from checking a file or detecting a collision after the complete chain. -/
theorem Schedule.build (s : Schedule (reg.map Prod.fst) xs order) (enough : xs.length ≤ n) :
    match buildWith t reg w hooks n xs with
    | .ok b => b.order = order
    | .error err => LinkError t reg w hooks order err := by
  have h := Proofs.classify (t := t) (hooks := hooks) s (s.perm.length_eq ▸ enough)
  cases eq : buildWith t reg w hooks n xs <;> rw [eq] at h <;> exact h

/-- All checked data and diagnostics are identical after changing the input index. -/
theorem Schedule.linkFiles_eq (s : Schedule [] xs order) (s' : Schedule [] ys order) :
    linkFiles t xs = (linkFiles t ys).map (Build.reindex (s.perm.trans s'.perm.symm)) :=
  Proofs.files_eq s s' _

variable {r : Rules} {D : Core.TypeModel} {adapter : Hooks (some r) D}
  {prev : List File} {imports : DevelopmentWith r D prev}

/-- The same completeness result holds when continuing a checked development. -/
theorem Schedule.linkAfter (s : Schedule (imports.exports.map Prod.fst) xs order)
    (valid : r.validTypes) (target : r.target matches .hol | .isabelle | .ocaml | .coq | .lem) :
    match Elaboration.linkAfter adapter imports xs with
    | .ok b => b.order = imports.order ++ order
    | .error e => LinkError r.target imports.exports imports.world
        (Hooks.forward (w := World.start r D) adapter imports.files.extension) order e :=
  Proofs.after_classify s valid target

/-- On success the linker checked the policy guards itself. -/
theorem Schedule.after_order (s : Schedule (imports.exports.map Prod.fst) xs order)
    {b : DevelopmentWith r D (prev ++ xs)} (ok : Elaboration.linkAfter adapter imports xs = .ok b) :
    b.order = imports.order ++ order :=
  Proofs.after_order s ok

theorem Schedule.linkAfter_eq (s : Schedule (imports.exports.map Prod.fst) xs order)
    (s' : Schedule (imports.exports.map Prod.fst) ys order) :
    Elaboration.linkAfter adapter imports xs = (Elaboration.linkAfter adapter imports ys).map
      (Build.reindex ((s.perm.trans s'.perm.symm).append_left prev)) :=
  Proofs.after_eq s s' (s.perm.trans s'.perm.symm)

end Silmaril.Logic.Lem.Elaboration.Scheduling
