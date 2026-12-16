module

public import Silmaril.SSA.AssertionPowerset.Ghost.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Ghost.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Ghost

open SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y : Type u} {P F : Set H} {c d : Beh H X}

theorem relate_eq (R : X → Y → Set H) (x : X) (h : H) :
    relate R x h = Catastrophic.defined {p | p.2 = h ∧ h ∈ R x p.1} :=
  Proofs.relate_eq R x h

variable [SSA.SepAlg H]

theorem guard_eq_iff : guard (star P Set.univ) c = guard (star P Set.univ) d ↔ Agree P c d :=
  Proofs.guard_eq_iff

theorem assume_seq (P : Set H) (c : Beh H X) :
    seq (assumePart P) (fun _ => c) = guard (star P Set.univ) c :=
  Proofs.assume_seq P c

theorem possible_iff {h : H} : h ∈ possible P ↔ ∃ g w, Join h g w ∧ w ∈ star P Set.univ :=
  Proofs.possible_iff

theorem possible_pure (p : Prop) : possible { _h : H | p } = { _h | p } :=
  Proofs.possible_pure p

theorem possible_emp (P : Set H) : emp ∈ possible P ↔ P.Nonempty :=
  Proofs.possible_emp P

theorem check_eq_ret {Q : Post H PUnit} (t : Triple F (checkPart P) Q) :
    Agree F (checkPart P) (ret .unit) ∧ Exact F (checkPart P) :=
  Proofs.check_eq_ret t

theorem possible_frame (U F P : Set H) : star U F ∩ possible P ⊆ star (U ∩ possible P) F :=
  Proofs.possible_frame U F P

theorem assume_valid (P U : Set H) : Triple U (assumePart P) (fun _ => U ∩ possible P) :=
  Proofs.assume_valid P U

theorem assume_cannot_acquire (h : H) (ne : h ≠ emp) :
    ¬ Triple {emp} (assumePart {h}) (fun _ => {h}) :=
  Proofs.assume_cannot_acquire h ne

theorem inhale_valid (P : Set H) : Triple {emp} (inhale P) (fun _ => P) :=
  Proofs.inhale_valid P

theorem inhale_exact (P : Set H) : Exact {emp} (inhale P) :=
  Proofs.inhale_exact P

theorem inhale_agree (e : Agree P c d) :
    Agree {emp} (seq (inhale P) (fun _ => c)) (seq (inhale P) (fun _ => d)) :=
  Proofs.inhale_agree e

theorem inhale_at (uniq : P.Subsingleton) {a g w : H} (ha : a ∈ P) (j : Join a g w) :
    inhale P g = Catastrophic.pure (PUnit.unit, w) :=
  Proofs.inhale_at uniq ha j

theorem inhale_agree_iff (uniq : P.Subsingleton) :
    Agree {emp} (seq (inhale P) (fun _ => c)) (seq (inhale P) (fun _ => d)) ↔ Agree P c d :=
  Proofs.inhale_agree_iff uniq

variable {L V : Type} [DecidableEq L]

theorem contents {l : L} {v : V} {w : Heap L V} :
    w ∈ star {Heap.cell l v} Set.univ ↔ w.get l = some v :=
  Proofs.contents

/-- (E5) A cell has a unique value even across different decompositions. -/
theorem cell_unique {l : L} {u v : V} (F : Set (Heap L V)) :
    star {Heap.cell l u} Set.univ ∩ star {Heap.cell l v} F ⊆
      star {h | u = v ∧ h = Heap.cell l v} F :=
  Proofs.cell_unique F

theorem possible_cell (l : L) (v : V) :
    Set.range (Heap.cell l) ∩ possible {Heap.cell l v} ⊆ {Heap.cell l v} :=
  Proofs.possible_cell l v

theorem bare_equality_unsound (l : L) (v : V) :
    let c := assumePart {Heap.cell l v}
    Triple {emp} c (fun _ => {emp}) ∧ c emp = ⊥ ∧ ¬ Agree {emp} c ⊥ ∧ ¬ Exact {emp} c :=
  Proofs.bare_equality_unsound l v

end Silmaril.SSA.AssertionPowerset.Ghost
