module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Cell.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Cell

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Cell.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace ACell

variable {𝔸 : Type*} {Fam : Type*}

/-- No cell composes with the whole cell. -/
theorem not_cjoin_full {a c : ACell Fam} {Q : Fam} {t : ℕ} : ¬ Cell.cjoin a (full Q t) c :=
  proof_not_cjoin_full

/-- The whole cell composes with no cell. -/
theorem not_full_cjoin {a c : ACell Fam} {Q : Fam} {t : ℕ} : ¬ Cell.cjoin (full Q t) a c :=
  fun h => not_cjoin_full (Cell.cjoin_comm h)

/-- A piece of a cell has its family and its first timestamp. -/
theorem cjoin_fam {a b c : ACell Fam} (h : Cell.cjoin a b c) : a.fam = c.fam ∧ a.t0 = c.t0 :=
  ⟨h.2.2.1.symm, h.2.2.2.1.symm⟩

section Nominal

variable [SMul (FinPerm 𝔸) Fam]

@[simp] theorem smul_q (π : FinPerm 𝔸) (c : ACell Fam) : (π • c).q = c.q := rfl

@[simp] theorem smul_fam (π : FinPerm 𝔸) (c : ACell Fam) : (π • c).fam = π • c.fam := rfl

@[simp] theorem smul_t0 (π : FinPerm 𝔸) (c : ACell Fam) : (π • c).t0 = c.t0 := rfl

theorem smul_full (π : FinPerm 𝔸) (Q : Fam) (t : ℕ) : π • full Q t = full (π • Q) t := rfl

end Nominal

end ACell

namespace RAV

namespace Atomic

open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

/-- (W1) for the memory with cells. -/
theorem cmem_w1 : NomSepAlg.W1 𝔸 (CMem 𝔸 Fam) := prodAlg_W1 mem_w1 FMap.w1

/-- (W1) for the parts of the stage: a memory with cells, and tokens. -/
theorem cpart_w1 {Fml : Type} [Nominal 𝔸 Fml] : NomSepAlg.W1 𝔸 (Part 𝔸 (CMem 𝔸 Fam) Fml) :=
  part_W1 cmem_w1

/-- The machine beside the cells faults where the machine does. -/
theorem machC_step_ne_none (a : (asigV 𝔸).Act) (m : CMem 𝔸 Fam) :
    (machC 𝔸 Fam).step a m ≠ none ↔ (mach 𝔸).step a m.1 ≠ none :=
  Machine.passive_step_ne_none _ a m

/-- A step of the machine is a step beside any cells that its new names avoid. -/
theorem ActStep.toC {a : (asigV 𝔸).Act} {m m' : Mem 𝔸} {B : Finset 𝔸} {b : (asigV 𝔸).Ret a.kind}
    (h : (mach 𝔸).ActStep a m B b m') (c : FMap 𝔸 (ACell Fam)) (hd : Disjoint B (supp c)) :
    (machC 𝔸 Fam).ActStep a (m, c) B b (m', c) :=
  Machine.ActStep.passive h c hd

/-- A step beside the cells is a step of the machine, and the cells are as they were. -/
theorem ActStep.ofC {a : (asigV 𝔸).Act} {m m' : CMem 𝔸 Fam} {B : Finset 𝔸}
    {b : (asigV 𝔸).Ret a.kind} (h : (machC 𝔸 Fam).ActStep a m B b m') :
    m'.2 = m.2 ∧ (mach 𝔸).ActStep a m.1 B b m'.1 :=
  Machine.ActStep.of_passive (w := m.1) (c := m.2) (w' := m'.1) (c' := m'.2) h

theorem equivariantC : (machC 𝔸 Fam).Equivariant := Machine.passive_equivariant equivariant

theorem noInventC : (machC 𝔸 Fam).NoInvent := Machine.passive_noInvent noInvent

theorem not_blockedC (a : (asigV 𝔸).Act) (m : CMem 𝔸 Fam) : (machC 𝔸 Fam).step a m ≠ some ∅ :=
  Machine.passive_not_blocked not_blocked a m

theorem localActC (a : (asigV 𝔸).Act) : (machC 𝔸 Fam).LocalAct a :=
  Machine.passive_localAct FMap.w1 (localAct a)

theorem viewGrowsC : ViewGrows (machC 𝔸 Fam) := passive_viewGrows viewGrows

end Atomic

end RAV

end SSA
