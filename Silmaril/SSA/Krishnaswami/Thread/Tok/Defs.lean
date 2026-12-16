module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Cells.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Tok.Cells

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Tok.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace LCell

variable {𝔸 : Type*} {Fml : Type*}

instance instCell : Cell (LCell Fml) where
  cjoin a b c := a.fml = b.fml ∧ c.fml = a.fml ∧ c.q = a.q + b.q ∧
    ¬ (a.held = true ∧ b.held = true) ∧ c.held = (a.held || b.held)
  cjoin_comm := by
    rintro a b c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm, h2.trans h1, by rw [h3, add_comm], fun h => h4 ⟨h.2, h.1⟩,
      by rw [h5, Bool.or_comm]⟩
  cjoin_assoc := by exact @proof_cjoin_assoc Fml
  cjoin_func := by
    rintro a b c c' ⟨-, h2, h3, -, h5⟩ ⟨-, k2, k3, -, k5⟩
    exact LCell.ext (h3.trans k3.symm) (h5.trans k5.symm) (h2.trans k2.symm)
  cjoin_cancel := by exact @proof_cjoin_cancel Fml
  cjoin_irrefl := by
    rintro a g ⟨-, -, h3, -, -⟩
    have := a.pos
    linarith

theorem cjoin_iff {a b c : LCell Fml} :
    Cell.cjoin a b c ↔ a.fml = b.fml ∧ c.fml = a.fml ∧ c.q = a.q + b.q ∧
      ¬ (a.held = true ∧ b.held = true) ∧ c.held = (a.held || b.held) :=
  Iff.rfl

section Nominal

variable [SMul (FinPerm 𝔸) Fml]

instance instSMul : SMul (FinPerm 𝔸) (LCell Fml) where
  smul π c := ⟨c.q, c.held, π • c.fml, c.pos, c.le⟩

end Nominal

instance instNominal [Nominal 𝔸 Fml] : Nominal 𝔸 (LCell Fml) where
  one_smul c := LCell.ext rfl rfl (one_smul _ c.fml)
  mul_smul π ρ c := LCell.ext rfl rfl (mul_smul π ρ c.fml)
  exists_supports c := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) c.fml
    exact ⟨s, fun π hπ => LCell.ext rfl rfl (hs π hπ)⟩

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]

/-- The names of a cell are those of its formula. -/
theorem supp_eq (c : LCell Fml) : supp (𝔸 := 𝔸) c = supp c.fml := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact supp_subset fun π hπ => LCell.ext rfl rfl (supp_supports c.fml π hπ)
  · exact supp_map_subset (fun c : LCell Fml => c.fml) (fun _ _ => rfl) c

instance instNomCell : NomCell 𝔸 (LCell Fml) where
  cjoin_smul π := by
    rintro a b c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨congrArg (π • ·) h1, congrArg (π • ·) h2, h3, h4, h5⟩
  cjoin_supp := by
    rintro a b c ⟨h1, h2, -, -, -⟩
    rw [supp_eq, supp_eq, supp_eq, h2, ← h1, Finset.union_self]

end LCell

/-- Tokens: the handles, the cells of the locks, and the run tokens.  A thread that is running
has a run token `a ↦ Q`: `fork` makes it beside the handle, and the `stop` of the thread takes it. -/
abbrev Tok (𝔸 : Type u) (Fml : Type u) : Type u :=
  FMap 𝔸 (Excl Fml) × FMap 𝔸 (LCell Fml) × FMap 𝔸 (Excl Fml)

/-- A part: a part of the state of the model, and tokens. -/
abbrev Part (𝔸 : Type u) (W : Type u) (Fml : Type u) : Type u := W × Tok 𝔸 Fml

open scoped ProdAlg

section Parts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

variable (W) in
/-- The part with the one handle `a ↦ Q`. -/
def hdl (a : 𝔸) (Q : Fml) : Part 𝔸 W Fml := (emp, FMap.single a ⟨Q⟩, FMap.empty, FMap.empty)

variable (W) in
/-- The part with the one cell `ℓ ↦ c`. -/
def cell (ℓ : 𝔸) (c : LCell Fml) : Part 𝔸 W Fml := (emp, FMap.empty, FMap.single ℓ c, FMap.empty)

variable (W) in
/-- The part with the one run token `a ↦ Q`: the thread `a` is running, and its handle has the
formula `Q`. -/
def runTok (a : 𝔸) (Q : Fml) : Part 𝔸 W Fml := (emp, FMap.empty, FMap.empty, FMap.single a ⟨Q⟩)

/-- `p` is a part of `z`. -/
def Sub {L : Type*} [SepAlg L] (p z : L) : Prop := ∃ r, Join r p z

end Parts

end SSA
