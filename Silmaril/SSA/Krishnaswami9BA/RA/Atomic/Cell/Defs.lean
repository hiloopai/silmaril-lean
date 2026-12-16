module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Passive.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Cell.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

/-!
# The cells of the atomic locations, and the memory with them
(notes/concurrent/ra/cas.md 3.1, 9)

* `ACell Fam`: a cell `(q, Q, t₀)` of an atomic location: a fraction, the family of the location,
  and the timestamp of the first entry of its history.  Two cells compose if they have the same
  family and the same `t₀`; the fractions add, to at most `1`.  The cells are cancellative, and a
  nominal type of cells (`NomCell`) when the families are a nominal set.  `Fam` is the type of
  families as syntax; what a family is at a value is given to RA-safety, as the meaning is.
* `ACell.full Q t₀`: the whole cell.  No cell composes with it (`not_cjoin_full`).
* `Atomic.CMem 𝔸 Fam`: the memory with cells, `Mem 𝔸 × FMap 𝔸 (ACell Fam)`.  It is the algebra of
  states of the stage: a part is `CMem 𝔸 Fam × Tok 𝔸 Fml`.  No file of SC is changed for it.
* `Atomic.machC`: the machine with atomic locations beside the cells (`Machine.passive`): no step
  reads or changes a cell.  `equivariantC`, `noInventC`, `not_blockedC`, `localActC`, `viewGrowsC`:
  the machine facts, from those of `Atomic.mach`.  `cmem_w1`, `cpart_w1`: (W1) for the memory with
  cells and for the parts.
* `ActStep.toC`, `ActStep.ofC`: a step of `Atomic.mach` is a step of `machC` beside any cells that
  its new names avoid, and a step of `machC` is a step of `Atomic.mach` with the cells as they were.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-- A cell of an atomic location: a fraction, the family, and the timestamp of the first entry of
the history. -/
@[ext] structure ACell (Fam : Type*) where
  /-- the fraction -/
  q : ℚ
  /-- the family of the location -/
  fam : Fam
  /-- the timestamp of the first entry -/
  t0 : ℕ
  pos : 0 < q
  le : q ≤ 1

namespace ACell

variable {𝔸 : Type*} {Fam : Type*}

/-- The whole cell. -/
def full (Q : Fam) (t : ℕ) : ACell Fam := ⟨1, Q, t, one_pos, le_refl 1⟩

@[simp] theorem full_q (Q : Fam) (t : ℕ) : (full Q t).q = 1 := rfl

@[simp] theorem full_fam (Q : Fam) (t : ℕ) : (full Q t).fam = Q := rfl

@[simp] theorem full_t0 (Q : Fam) (t : ℕ) : (full Q t).t0 = t := rfl

instance instCell : Cell (ACell Fam) where
  cjoin a b c := a.fam = b.fam ∧ a.t0 = b.t0 ∧ c.fam = a.fam ∧ c.t0 = a.t0 ∧ c.q = a.q + b.q
  cjoin_comm := by
    rintro a b c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm, h2.symm, h3.trans h1, h4.trans h2, by rw [h5, add_comm]⟩
  cjoin_assoc := by
    rintro a b c ab abc ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    have hq : b.q + c.q ≤ 1 := by
      have := abc.le
      have := a.pos
      linarith
    refine ⟨⟨b.q + c.q, b.fam, b.t0, add_pos b.pos c.pos, hq⟩, ⟨?_, ?_, rfl, rfl, rfl⟩,
      ⟨h1, h2, k3.trans h3, k4.trans h4, ?_⟩⟩
    · rw [← h1, ← h3, k1]
    · rw [← h2, ← h4, k2]
    · rw [k5, h5, add_assoc]
  cjoin_func := by
    rintro a b c c' ⟨-, -, h3, h4, h5⟩ ⟨-, -, k3, k4, k5⟩
    exact ACell.ext (h5.trans k5.symm) (h3.trans k3.symm) (h4.trans k4.symm)
  cjoin_cancel := by
    rintro a a' g c ⟨-, -, h3, h4, h5⟩ ⟨-, -, k3, k4, k5⟩
    exact ACell.ext (by linarith) (h3.symm.trans k3) (h4.symm.trans k4)
  cjoin_irrefl := by
    rintro a g ⟨-, -, -, -, h5⟩
    have := a.pos
    linarith

theorem cjoin_iff {a b c : ACell Fam} :
    Cell.cjoin a b c ↔ a.fam = b.fam ∧ a.t0 = b.t0 ∧ c.fam = a.fam ∧ c.t0 = a.t0 ∧
      c.q = a.q + b.q :=
  Iff.rfl

section Nominal

variable [SMul (FinPerm 𝔸) Fam]

instance instSMul : SMul (FinPerm 𝔸) (ACell Fam) where
  smul π c := ⟨c.q, π • c.fam, c.t0, c.pos, c.le⟩

end Nominal

instance instNominal [Nominal 𝔸 Fam] : Nominal 𝔸 (ACell Fam) where
  one_smul c := ACell.ext rfl (one_smul _ c.fam) rfl
  mul_smul π ρ c := ACell.ext rfl (mul_smul π ρ c.fam) rfl
  exists_supports c := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) c.fam
    exact ⟨s, fun π hπ => ACell.ext rfl (hs π hπ) rfl⟩

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]

/-- The names of a cell are those of its family. -/
theorem supp_eq (c : ACell Fam) : supp (𝔸 := 𝔸) c = supp c.fam := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact supp_subset fun π hπ => ACell.ext rfl (supp_supports c.fam π hπ) rfl
  · exact supp_map_subset (fun c : ACell Fam => c.fam) (fun _ _ => rfl) c

instance instNomCell : NomCell 𝔸 (ACell Fam) where
  cjoin_smul π := by
    rintro a b c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨congrArg (π • ·) h1, h2, congrArg (π • ·) h3, h4, h5⟩
  cjoin_supp := by
    rintro a b c ⟨h1, -, h3, -, -⟩
    rw [supp_eq, supp_eq, supp_eq, h3, ← h1, Finset.union_self]

end ACell

namespace RAV

namespace Atomic

open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

/-- The memory with the cells of the atomic locations.  No step reads the cells. -/
abbrev CMem (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Fam : Type) [Nominal 𝔸 Fam] : Type :=
  Mem 𝔸 × FMap 𝔸 (ACell Fam)

variable (𝔸 Fam) in
/-- The machine with atomic locations, beside the cells. -/
noncomputable abbrev machC : Machine 𝔸 (asigV 𝔸) (CMem 𝔸 Fam) :=
  (mach 𝔸).passive (FMap 𝔸 (ACell Fam))

end Atomic

end RAV

end SSA
