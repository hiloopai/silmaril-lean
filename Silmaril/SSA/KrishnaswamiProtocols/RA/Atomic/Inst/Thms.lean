module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Inst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.Inst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- The application of a family to a value is equivariant. -/
theorem iapp_smul (π : FinPerm 𝔸) (Q : IFam 𝔸) (v : Val 𝔸) :
    iapp (π • Q) (π • v) = π • iapp Q v :=
  proof_iapp_smul π Q v

/-- `l ↦ v` is equivariant. -/
theorem ptsTo_smul {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] (π : FinPerm 𝔸) {l : 𝔸}
    {v : Val 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} (hp : p ∈ ptsTo Fam Fml l v V) :
    π • p ∈ ptsTo Fam Fml (π l) (π • v) (π • V) :=
  proof_ptsTo_smul π hp

/-- The token is equivariant. -/
theorem atTok_smul {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] (π : FinPerm 𝔸) {q : ℚ}
    {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} (hp : p ∈ atTok Fml q l Q V) :
    π • p ∈ atTok Fml q (π l) (π • Q) (π • V) :=
  proof_atTok_smul π hp

/-- The meaning is equivariant. -/
theorem isem_smul (π : FinPerm 𝔸) (φ : IFml 𝔸) (V : RA.View 𝔸)
    (p : APart 𝔸 (IFam 𝔸) (IFml 𝔸)) (hp : p ∈ isem φ V) : π • p ∈ isem (π • φ) (π • V) :=
  proof_isem_smul π φ V p hp

/-- The meaning grows with the view. -/
theorem isem_mono : (isem (𝔸 := 𝔸)).Mono :=
  proof_isem_mono

/-! ## The hypotheses of the lock and of `flip_at` -/

/-- `lock c` is the family of a lock that protects the bit at `c`. -/
theorem lockFam (c : 𝔸) :
    LockFam (isem (𝔸 := 𝔸)) iapp (IFam.lock c) (bitAt (IFam 𝔸) (IFml 𝔸) c) where
  free V := by rw [iapp_zero]; rfl
  held V := by rw [iapp_one]; rfl
  other x h0 h1 V := by rw [iapp_other c h0 h1]; rfl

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
theorem bit_of_res {N N₁ : Finset 𝔸} {x x₁ : Val 𝔸} {V V₁ : RA.View 𝔸} {m m₁ : Mem 𝔸}
    (heq : Res.mk N (x, V, m) = Res.mk N₁ (x₁, V₁, m₁))
    (hx : x₁ = Val.num 0 ∨ x₁ = Val.num 1) : x = Val.num 0 ∨ x = Val.num 1 :=
  proof_bit_of_res heq hx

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

end Atomic

end RAV

end SSA
