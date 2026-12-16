module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Defs
import Silmaril.Proofs.SSA.Krishnaswami599.RA.Atomic.World

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/World.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X]

namespace WData

variable (d : WData 𝔸 S Mem Fml X)

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] in
theorem part_setThr (g : Part 𝔸 Mem Fml) (i : Thr 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 Mem Fml) :
    (d.setThr i c p).part g = Function.update (d.part g) (.thr i) p :=
  proof_part_setThr d g i c p

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] in
theorem part_setLp (g : Part 𝔸 Mem Fml) (ℓ : 𝔸) (r : Part 𝔸 Mem Fml) :
    (d.setLp ℓ r).part g = Function.update (d.part g) (.lock ℓ) r :=
  proof_part_setLp d g ℓ r

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] in
theorem part_setX (g x : Part 𝔸 Mem Fml) :
    (d.setX x).part g = Function.update (d.part g) .ext x := by
  funext s
  cases s <;> simp [part, setX]

end WData

@[simp] theorem thr_mem_wslots {σ : St 𝔸 S X} {i : Thr 𝔸} :
    WSlot.thr i ∈ wslots σ ↔ i ∈ σ.threads := by
  simp [wslots]

omit [Infinite 𝔸] in
@[simp] theorem lock_mem_wslots {σ : St 𝔸 S X} {ℓ : 𝔸} :
    WSlot.lock ℓ ∈ wslots σ ↔ ℓ ∈ σ.lk.dom := by
  simp [wslots]

@[simp] theorem ext_mem_wslots {σ : St 𝔸 S X} : WSlot.ext ∈ wslots σ := by simp [wslots]

@[simp] theorem env_mem_wslots {σ : St 𝔸 S X} : WSlot.env ∈ wslots σ := by simp [wslots]

omit [Infinite 𝔸] in
theorem wslots_congr {σ σ' : St 𝔸 S X} (ht : σ'.threads = σ.threads) (hl : σ'.lk = σ.lk) :
    wslots σ' = wslots σ := by
  unfold wslots
  rw [ht, hl]

end RAV

end SSA
