module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.CASUse

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- The application of a family to a value is equivariant. -/
theorem iapp_smul (π : FinPerm 𝔸) (Q : IFam 𝔸) (v : Val 𝔸) :
    iapp (π • Q) (π • v) = π • iapp Q v :=
  proof_iapp_smul π Q v

/-- The meaning is equivariant. -/
theorem isem_smul (π : FinPerm 𝔸) (φ : IFml 𝔸) (V : RA.View 𝔸)
    (p : APart 𝔸 (IFam 𝔸) (IFml 𝔸)) (hp : p ∈ isem φ V) : π • p ∈ isem (π • φ) (π • V) :=
  proof_isem_smul π φ V p hp

/-- The meaning grows with the view. -/
theorem isem_mono : (isem (𝔸 := 𝔸)).Mono :=
  proof_isem_mono

/-- A product of two precise formulas is precise. -/
theorem isem_precise_star {A B : IFml 𝔸} (hA : RPrecise isem A) (hB : RPrecise isem B) :
    RPrecise (isem (𝔸 := 𝔸)) (IFml.star A B) :=
  proof_isem_precise_star hA hB

/-- **The instance has what `flip_at` uses.** -/
def flipSem : FlipSem (isem (𝔸 := 𝔸)) iapp where
  fam := IFam.lock
  tok k c := IFml.tok (1 / 2) k (IFam.lock c)
  tok_smul _ _ _ := rfl
  mono := isem_mono
  lock := lockFam
  tok_sem _ _ _ := rfl

section Closed

variable {X : Type} [Nominal 𝔸 X]

/-- **A closed program with a triple from `emp` has no run that faults**, from any memory and at
any view, on the machine of the stage. -/
theorem closed_not_faults {c : Tree (thrSigF 𝔸 (IFml 𝔸) (asig 𝔸)).R X}
    {B : X → VAssn 𝔸 (IFam 𝔸) (IFml 𝔸)}
    (h : Protocols.ATriple isem iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) c B) (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget c), Views.init V) m :=
  proof_closed_not_faults h m V

/-- **A closed program with a triple from `emp` returns what its postcondition says**, up to the
new names of the run. -/
theorem closed_exits {c : Tree (thrSigF 𝔸 (IFml 𝔸) (asig 𝔸)).R X}
    {B : X → VAssn 𝔸 (IFam 𝔸) (IFml 𝔸)}
    (h : Protocols.ATriple isem iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) c B) {m m' : Mem 𝔸}
    {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : X}
    (hx : RPoolExitsV (mach 𝔸) (St.init (Tree.forget c), Views.init V) m N x V' m') :
    ∃ (N₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (p₁ : APart 𝔸 (IFam 𝔸) (IFml 𝔸)),
      Res.mk N (x, V', m') = Res.mk N₁ (x₁, V₁, m₁) ∧ p₁ ∈ B x₁ V₁ :=
  proof_closed_exits h hx

/-- A result that is a number is the result of every representative of the outcome. -/
theorem num_of_res {N N₁ : Finset 𝔸} {x x₁ : Val 𝔸} {V V₁ : RA.View 𝔸} {m m₁ : Mem 𝔸}
    (heq : Res.mk N (x, V, m) = Res.mk N₁ (x₁, V₁, m₁)) {n : ℕ} (hx : x₁ = Val.num n) :
    x = Val.num n :=
  proof_num_of_res heq hx

/-- A result that is a bit is the result of every representative of the outcome. -/
theorem bit_of_res {N N₁ : Finset 𝔸} {x x₁ : Val 𝔸} {V V₁ : RA.View 𝔸} {m m₁ : Mem 𝔸}
    (heq : Res.mk N (x, V, m) = Res.mk N₁ (x₁, V₁, m₁))
    (hx : x₁ = Val.num 0 ∨ x₁ = Val.num 1) : x = Val.num 0 ∨ x = Val.num 1 :=
  hx.imp (num_of_res heq) (num_of_res heq)

/-- **`flip_at` does not fault**: from any memory and at any view, no run of the RA pool on the
machine of the stage faults.  There is no race on the cell that the lock protects. -/
theorem flipAt_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸)
      (St.init (Tree.forget (flipAt (IFml 𝔸) (flipSem (𝔸 := 𝔸)).tok)), Views.init V) m :=
  closed_not_faults (flipSem (𝔸 := 𝔸)).flipAt_triple m V

/-- **`flip_at` returns a bit**: a run that exits returns `0` or `1`. -/
theorem flipAt_exits_bit {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.forget (flipAt (IFml 𝔸) (flipSem (𝔸 := 𝔸)).tok)), Views.init V) m N x V'
      m') : x = Val.num 0 ∨ x = Val.num 1 := by
  obtain ⟨N₁, x₁, V₁, m₁, p₁, heq, hb, -⟩ :=
    closed_exits (flipSem (𝔸 := 𝔸)).flipAt_triple hx
  exact bit_of_res heq hb

/-- **`lock_use` does not fault.** -/
theorem lockUse_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget (lockUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m :=
  closed_not_faults (flipSem (𝔸 := 𝔸)).lockUse_triple m V

/-- **`lock_use` returns a bit.** -/
theorem lockUse_exits_bit {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.forget (lockUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m N x V' m') :
    x = Val.num 0 ∨ x = Val.num 1 := by
  obtain ⟨N₁, x₁, V₁, m₁, p₁, heq, hb⟩ := closed_exits (flipSem (𝔸 := 𝔸)).lockUse_triple hx
  exact bit_of_res heq hb

end Closed

end Atomic.CASUse

end RAV

end SSA
