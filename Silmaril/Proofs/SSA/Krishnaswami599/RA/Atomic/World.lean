module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/World.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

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
theorem proof_part_setThr (g : Part 𝔸 Mem Fml) (i : Thr 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 Mem Fml) :
    (d.setThr i c p).part g = Function.update (d.part g) (.thr i) p := by
  funext s
  cases s with
  | thr j =>
    by_cases h : j = i
    · subst h
      simp [part, setThr]
    · rw [Function.update_of_ne (fun e => h (WSlot.thr.inj e))]
      simp [part, setThr, h]
  | lock ℓ => rfl
  | ext => rfl
  | env => rfl

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] in
theorem proof_part_setLp (g : Part 𝔸 Mem Fml) (ℓ : 𝔸) (r : Part 𝔸 Mem Fml) :
    (d.setLp ℓ r).part g = Function.update (d.part g) (.lock ℓ) r := by
  funext s
  cases s with
  | thr j => rfl
  | lock ℓ' =>
    by_cases h : ℓ' = ℓ
    · subst h
      simp [part, setLp]
    · rw [Function.update_of_ne (fun e => h (WSlot.lock.inj e))]
      simp [part, setLp, h]
  | ext => rfl
  | env => rfl

end WData

end RAV

end SSA
