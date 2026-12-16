module

public import Silmaril.SSA.HeapInterference.Pool
public import Silmaril.SSA.OuterSoundness.Thms

import Silmaril.Proofs.SSA.HeapInterference.Equations

/-! # Three typed failures and the competing region
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Failure in the opposite orientation, with typings exchanged. -/
theorem Counterexample.symm {p : Option ℕ} {n : ℕ} {r s : Region 𝔸}
    (h : Counterexample p n r s) : Counterexample p n s r :=
  Proofs.Counterexample.symm h

/-- Neither flag nor a change of exit refinement can recover the equation. -/
theorem Counterexample.not_derivable {p : Option ℕ} {n : ℕ} {r s : Region 𝔸}
    (h : Counterexample p n r s) (b : Bool) (L : LTyR (thr 𝔸).parts ctx (.arr .unit)) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L r s (liftA (thr 𝔸) (cell 𝔸 p))) :=
  Proofs.Counterexample.not_derivable h b L

/-- Even strictly exact havoc cannot be erased. -/
theorem exhale_inhale (n : ℕ) :
    Counterexample (some n) n (CTm.havoc (cell 𝔸 (some n)) (done 𝔸)) (done 𝔸) :=
  Proofs.exhale_inhale n

/-- An atomic write is distinguishable from giving up and refilling the cell. -/
theorem write_refill (n : ℕ) :
    Counterexample none n (write 𝔸 n) (refill none (some n) (done 𝔸)) :=
  Proofs.write_refill n

/-- Overwriting the result of havoc does not hide the release. -/
theorem havoc_write (n : ℕ) :
    Counterexample none n (CTm.havoc (cell 𝔸 none) (write 𝔸 n)) (write 𝔸 n) :=
  Proofs.havoc_write n

/-- The competitor can start with no resources. -/
theorem competitor_typed :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 0) (competitor 𝔸) .emp (Fx.both Fx.none Fx.one)) :=
  Proofs.competitor_typed

/-- Its denotation is exactly the competing tree of the observation. -/
theorem den_competitor (γ : (model 𝔸).env ctx) :
    (competitor 𝔸).den γ = Tree.thrF (waiting γ.2).1 :=
  Proofs.den_competitor γ

end SSA.HeapInterference
