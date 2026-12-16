module

public import Silmaril.SSA.HeapInterference.Replace
public import Silmaril.SSA.HeapInterference.Static

import Silmaril.Proofs.SSA.HeapInterference.Thms

/-! # Typed counterexamples to concurrent heap equations
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Sequencing an unused unit result with immediate return preserves the counterexample. -/
theorem Counterexample.ignoreUnit {p : Option ℕ} {n : ℕ} {r s : Region 𝔸}
    (h : Counterexample p n r s) :
    Counterexample p n (.slet (.lam (done 𝔸).wk) r) s :=
  Proofs.Counterexample.ignoreUnit h

/-- Discard fails for this partially typed region despite fixed-frame read-only behavior. -/
theorem discard (n : ℕ) :
    Counterexample (some n) n
      (.slet (.lam (done 𝔸).wk) (CTm.havoc (cell 𝔸 (some n)) (done 𝔸))) (done 𝔸) :=
  Proofs.discard n

end SSA.HeapInterference
