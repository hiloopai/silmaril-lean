module

import Silmaril.SSA.KrishnaswamiCASUse.Thms

/-! Silmaril clients of Neel Krishnaswami’s CAS protocols at `23870e57`. -/

open SSA RAV RAV.Atomic
open scoped ProdAlg

-- The lock-only model remains available by its original names.
example (c : ℕ) : iapp (.lock c) (.num 0) = IFml.bit c :=
  iapp_zero c

namespace SSA.RAV.Atomic.CASUse

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- CAS failure feeds the observed value to the next round. Success returns the old value.
example (x y : Val ℕ) :
    incrCont (IFml ℕ) x (.inl y) = Tree.ret (.inr y) ∧
    incrCont (IFml ℕ) x (.inr PUnit.unit) = Tree.ret (.inl x) :=
  ⟨rfl, rfl⟩

-- On failure the lock retries without using the observed value.
example (y : Val ℕ) :
    casCont ℕ (IFml ℕ) (.inl y) = Tree.ret (.inr PUnit.unit) ∧
    casCont ℕ (IFml ℕ) (.inr PUnit.unit) = Tree.ret (.inl PUnit.unit) :=
  ⟨rfl, rfl⟩

-- Instantiate the two loop triples at a fractional token.
example (l : 𝔸) :
    Protocols.ATriple isem iapp {l}
      (vstar (atTok (IFml 𝔸) (1 / 2) l IFam.counter) (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True))
      (incr (IFml 𝔸) l)
      (fun x V => {p | (∃ n, x = Val.num n) ∧ p ∈ atTok (IFml 𝔸) (1 / 2) l IFam.counter V}) :=
  counterFam.incr isem_mono (Finset.mem_singleton_self l)

example (k c : 𝔸) :
    Protocols.ATriple isem iapp {k} (atTok (IFml 𝔸) (1 / 2) k (IFam.lock c))
      (lockAtCas (IFml 𝔸) k) (fun _ =>
        vstar (atTok (IFml 𝔸) (1 / 2) k (IFam.lock c)) (bitAt (IFam 𝔸) (IFml 𝔸) c)) :=
  (lockFam c).lockCas isem_mono (Finset.mem_singleton_self k)

-- The message family contributes a cell only at 1.
example (x : ℕ) :
    iapp (.msg x) (.num 1) = IFml.pts x (.num 37) ∧ iapp (.msg x) (.num 0) = .emp :=
  ⟨iapp_msg_one x, iapp_msg_other x (by simp)⟩

example (u v : Val 𝔸) :
    RPrecise isem (IFml.star (iapp IFam.counter u) (iapp IFam.counter v)) :=
  isem_precise_star (counter_precise u) (counter_precise v)

example (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (Atomic.mach 𝔸)
      (St.init (Tree.forget (counterUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m ∧
    ¬ RPoolFaults (Atomic.mach 𝔸)
      (St.init (Tree.forget (lockCasUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m :=
  ⟨counterUse_not_faults m V, lockCasUse_not_faults m V⟩

-- A name cannot be the observed counter result, even among newly allocated names.
example (m m' : Mem 𝔸) (V V' : RA.View 𝔸) (N : Finset 𝔸) (a : 𝔸) :
    ¬ RPoolExitsV (Atomic.mach 𝔸)
      (St.init (Tree.forget (counterUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V)
      m N (Val.name a) V' m' := by
  intro h
  obtain ⟨n, impossible⟩ := counterUse_exits_nat h
  cases impossible

example (m m' : Mem 𝔸) (V V' : RA.View 𝔸) (N : Finset 𝔸) :
    ¬ RPoolExitsV (Atomic.mach 𝔸)
      (St.init (Tree.forget (lockCasUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V)
      m N (Val.num 2) V' m' := by
  intro h
  rcases lockCasUse_exits_bit h with he | he <;> have := Val.num.inj he <;> omega

end SSA.RAV.Atomic.CASUse
