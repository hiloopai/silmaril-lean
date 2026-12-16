module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.Krishnaswami599.RA.Atomic.Clauses.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# The world of the atomic locations (notes/concurrent/ra/cas.md 4.1, G6; 4.3)

The extension of the world (`RA/Atomic/World.lean`) for the family of the four atomic operations.
The pool runs the machine with atomic locations; the parts have the cells beside the memory.

* `join_hpt_of_not_mem`, `join_hpt_erase`, `hpt_sub`, `hpt_replace`; `join_acell_of_not_mem`,
  `join_acell_erase`, `acell_sub`, `acell_sub_full`, `acell_full_sub`: a history and a cell of an
  atomic location, in a part and in the whole.
* `AtOk`: (G6) for one location, with its family `Q`, its history `h` and the part `ρ` that the last
  entry holds: the part of the location in the world is `pt(l, h) · ρ`; (a) the history is a chain;
  (b) `ρ` is in `Q` at the value of the last entry, at the view of the last entry; (c) `Q` is
  satisfiable at the value of every entry; (d) `Q` is precise at every value.
* `AtInv`: the invariant of the extension: its part is the product of the parts of a finite set of
  locations, each is `AtOk` for some `Q`, `h`, `ρ`, and the cell of the whole there is the whole
  cell `(1, Q, ts(first(h)))`; the whole has no other cell.
* `besideC`: the machine with atomic locations, beside the machine with the cells.
* `extra_allocAt`, `extra_cas`, `extra_xchg`, `extra_unshare`: the four cases of (RA-K).
* `atExt`: the extension.  `AGood`: the world of the stage.  `AGood.not_fault`, `AGood.step`,
  `AGood.not_faults`: (RA-K) for the RA pool on the machine with atomic locations.
* `aSafe_not_faults`: a closed program that is RA-safe has no run that faults.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The invariant -/

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-- (G6) for one atomic location, with the family `Q`, the history `h` and the part `ρ`. -/
structure AtOk (l : 𝔸) (Q : Fam) (h : Hist 𝔸) (ρ fl : APart 𝔸 Fam Fml) : Prop where
  /-- the part of the location in the world: the history, and the part that the last entry holds -/
  join : Join (hpt Fam Fml l h) ρ fl
  /-- (a) the history is a chain -/
  chain : h.Chain
  /-- (b) the last entry holds a part of the family at its value, at its view -/
  last : ρ ∈ semR (app Q h.lastVal) h.lastVw
  /-- (c) the family is satisfiable at the value of every entry -/
  sat : ∀ t e, h.msg t = some e → Sat semR (app Q e.1)
  /-- (d) the family is precise at every value -/
  prec : ∀ u, RPrecise semR (app Q u)

/-- **The invariant of the atomic locations.**  The part of the extension is the product of the
parts of the atomic locations; each has (G6), and the cell of the whole there is the whole cell;
the whole has no other cell. -/
def AtInv (x : APart 𝔸 Fam Fml) (zm : CMem 𝔸 Fam) : Prop :=
  ∃ (locs : Finset 𝔸) (part : 𝔸 → APart 𝔸 Fam Fml), BigJoin part locs x ∧
    (∀ l ∈ locs, ∃ (Q : Fam) (h : Hist 𝔸) (ρ : APart 𝔸 Fam Fml),
      AtOk semR app l Q h ρ (part l) ∧ zm.2.val l = some (ACell.full Q h.firstTs)) ∧
    ∀ l ∉ locs, zm.2.val l = none

variable {semR app}

/-! ## The machine, beside the machine with the cells -/

variable (𝔸 Fam) in
/-- The machine with atomic locations, beside the machine with the cells: the memory of the pool
is the memory of the whole, without the cells. -/
def besideC : Beside (mach 𝔸) (machC 𝔸 Fam) where
  mem := Prod.fst
  fault h := (machC_step_ne_none _ _).1 h
  step {_ zm _ _ _} h hd := ⟨(_, zm.2), ActStep.toC h zm.2 (hd.mono_right (by
    rw [show supp (𝔸 := 𝔸) zm = supp zm.1 ∪ supp zm.2 from supp_prod zm.1 zm.2]
    exact Finset.subset_union_right)), rfl⟩

/-! ## The four cases of (RA-K) -/

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

/-- What a case of (RA-K) gives, for a step with the result `b`, the view `V'` and the memory
`m'`. -/
def Goes (G z : APart 𝔸 Fam Fml) (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)
    (D : Finset 𝔸) {R : Type} (K : XCont 𝔸 (CMem 𝔸 Fam) Fml R) (b : R) (V' : RA.View 𝔸)
    (m' : Mem 𝔸) : Prop :=
  ∃ (D' : Finset 𝔸) (p' x' Gx' : APart 𝔸 Fam Fml) (zm' : CMem 𝔸 Fam), D ⊆ D' ∧ K D' V' b p' ∧
    Join x' G Gx' ∧ Join p' Gx' (zm', z.2) ∧ zm'.1 = m' ∧ AtInv semR app x' zm' ∧
    supp (𝔸 := 𝔸) zm' ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D'

end Atomic

end RAV

end SSA
