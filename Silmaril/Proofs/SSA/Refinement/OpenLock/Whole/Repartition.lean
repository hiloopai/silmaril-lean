module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-! Redistribute lock shares between the singleton and its environment. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {sem : F → Set (Part A W F)} {T : Tbl A W F} {t : A}
  {c : Tree (thrSigF A F S).R X} {o : Option F} {p g p' g' v z : Part A W F}

private theorem split_again {L I : Type*} [SepAlg L] [DecidableEq I] {f f' : I → L}
    {s : Finset I} {i j : I} {v z : L} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (prod : BigJoin f s z) (init : Join (f i) (f j) v) (next : Join (f' i) (f' j) v)
    (eq : ∀ k ≠ i, k ≠ j → f k = f' k) : BigJoin f' s z := by
  obtain ⟨_, _, rest, a, _, b⟩ := BigJoin.take2 hi hj ne prod
  obtain ⟨_, old, tail⟩ := join_assoc' b a
  rw [join_func old init] at tail
  obtain ⟨_, a', b'⟩ := join_assoc next tail
  refine BigJoin.of_take hi (BigJoin.of_take (Finset.mem_erase.mpr ⟨ne.symm, hj⟩) ?_ a') b'
  exact rest.congr (fun k hk => eq k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
    (Finset.ne_of_mem_erase hk))

theorem repartition (fit : FitsAt sem (Cfg.one T t c p o) g z)
    (init : Join p g v) (next : Join p' g' v) : FitsAt sem (Cfg.one T t c p' o) g' z := by
  refine ⟨?_, fit.agree, fit.good, fit.out⟩
  let σ := Cfg.one T t c p o
  let τ := Cfg.one T t c p' o
  refine split_again (f := σ.part g) (f' := τ.part g') (i := .thr t) (j := .env) (v := v)
    (Cfg.thr_mem_slots.mpr (Finset.mem_singleton_self _)) (by simp) (by simp) fit.prod ?_ ?_ ?_
  · simpa [σ, Cfg.one, Cfg.part] using init
  · simpa [τ, Cfg.one, Cfg.part] using next
  · intro k h k'
    cases k with
    | thr a =>
      have ne : a ≠ t := fun e => h (congrArg Slot.thr e)
      simp [σ, τ, Cfg.one, Cfg.part, ne]
    | env => exact (k' rfl).elim
    | tok | out | rest | ent | lock => rfl

end SSA.Refinement.OpenLock.Whole.Proofs
