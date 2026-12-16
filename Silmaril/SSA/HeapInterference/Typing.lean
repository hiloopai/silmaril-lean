module

public import Silmaril.SSA.HeapInterference.Runs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

import Silmaril.Proofs.SSA.HeapInterference.Typing

/-! # Derivations with a common refined unit exit
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Interpret the predicate at the parameter address. -/
theorem family_eq (γ : (model 𝔸).env ctx) (p : Option ℕ) :
    ((cell 𝔸 p).wk (A := .unit)).fam γ = family γ.2 p :=
  Proofs.family_eq γ p

/-- Strict exactness, the side condition of exhale-inhale. -/
theorem exact_cell (n : ℕ) (γ : (model 𝔸).env ctx) :
    ((cell 𝔸 (some n)).sat γ).Subsingleton :=
  Proofs.exact_cell n γ

/-- Return with the exact cell in either mode. -/
theorem done_typed (μ : Mode) (n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (target 𝔸 n) (done 𝔸) (liftA (thr 𝔸) (cell 𝔸 (some n))) Fx.one) :=
  Proofs.done_typed μ n

/-- Write from any old contents in either mode. -/
theorem write_typed (μ : Mode) (n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (target 𝔸 n) (write 𝔸 n) (liftA (thr 𝔸) (cell 𝔸 none))
        (Fx.both Fx.detNb Fx.one)) :=
  Proofs.write_typed μ n

/-- A partial typing of the continuation suffices. The inhale promises no progress. -/
theorem refill_typed (p q : Option ℕ) {r : Region 𝔸} {n : ℕ} {ε : Fx}
    (hr : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 n) r (liftA (thr 𝔸) (cell 𝔸 q)) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 n) (refill p q r) (liftA (thr 𝔸) (cell 𝔸 p))
        (Fx.both Fx.detNb (Fx.both Fx.none ε))) :=
  Proofs.refill_typed p q hr

end SSA.HeapInterference
