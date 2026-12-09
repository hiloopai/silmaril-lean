module

public import Silmaril.Cerberus.Bmc.SameLoc.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.SameLoc

open Silmaril.Cerberus.Bmc
open Silmaril.Cerberus.Bmc.BaseWitness Silmaril.Cerberus.Bmc.Cat Silmaril.Cerberus.Bmc.SameLoc

variable {n : Nat}

theorem checkPair_iff (a b : Kind) (x y : Span) (loc : Bool) :
    checkPair a b x y loc = true ↔ Equations a b x y loc := by
  cases a <;> cases b <;> cases loc <;>
    simp [checkPair, Equations, Covered, Reads, Writes, Mixed, Kind.isRead, Kind.isWrite,
      and_assoc]

theorem check_iff (kind : Fin n → Kind) (span : Fin n → Span) (loc : Matrix n) :
    check kind span loc = true ↔
      ∀ a b, Equations (kind a) (kind b) (span a) (span b) (loc a b) := by
  simp [check, checkPair_iff]

private theorem mem_pairs (xs ys : List (Fin n)) (a b : Fin n) :
    (a, b) ∈ xs.flatMap (fun x => ys.map (fun y => (x, y))) ↔ a ∈ xs ∧ b ∈ ys := by
  simp [List.mem_flatMap, List.mem_map, and_assoc, and_left_comm, and_comm]

theorem covered_iff (kind : Fin n → Kind) (a b : Fin n) :
    let rs := (vertices n).filter fun i => (kind i).isRead
    let ws := (vertices n).filter fun i => (kind i).isWrite
    let pairs := fun (xs ys : List (Fin n)) => xs.flatMap fun x => ys.map fun y => (x, y)
    Covered (kind a) (kind b) ↔
      (a, b) ∈ pairs rs rs ++ pairs ws ws ++ pairs ws rs ++ pairs rs ws := by
  simp only [Covered, Reads, Writes, Mixed, List.mem_append, mem_pairs, List.mem_filter,
    mem_vertices, true_and, or_assoc]
  rw [and_comm (b := (kind a).isWrite = true)]

private theorem eq_propose (a b : Kind) (x y : Span) (loc : Bool) :
    checkPair a b x y loc = true → loc = propose a b x y := by
  unfold checkPair propose
  generalize decide (x.base = y.base) = eqBase
  generalize decide (y.contains x.base) = inY
  generalize decide (x.contains y.base) = inX
  revert eqBase inY inX loc
  cases a <;> cases b <;> decide

theorem build_eq_some_iff (kind : Fin n → Kind) (span : Fin n → Span) (loc : Matrix n) :
    build kind span = some loc ↔
      ∀ a b, Equations (kind a) (kind b) (span a) (span b) (loc a b) := by
  let proposed := fun a b => propose (kind a) (kind b) (span a) (span b)
  change (if check kind span proposed then some proposed else none) = some loc ↔ _
  constructor
  · split
    · intro h
      rw [← Option.some.inj h]
      exact (check_iff kind span proposed).mp ‹check kind span proposed = true›
    · simp
  · intro h
    have hloc : loc = proposed := by
      funext a b
      exact eq_propose _ _ _ _ _ ((checkPair_iff ..).mpr (h a b))
    subst loc
    simp [(check_iff kind span proposed).mpr h]

theorem buildCandidate_sound (c out : ConcreteRC11.Candidate n) (span : Fin n → Span)
    (h : buildCandidate c span = some out) :
    out.event = c.event ∧ checkWitness out.witness span = true := by
  unfold buildCandidate at h
  cases hm : build c.witness.kind span with
  | none => simp [hm] at h
  | some loc =>
    simp [hm] at h
    subst out
    exact ⟨rfl, (check_iff ..).mpr ((build_eq_some_iff ..).mp hm)⟩

end Silmaril.Proofs.Cerberus.Bmc.SameLoc
