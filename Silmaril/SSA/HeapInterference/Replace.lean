module

public import Silmaril.SSA.HeapInterference.Equations
public import Silmaril.SSA.Krishnaswami.Ref.Replace.Thms

import Silmaril.Proofs.SSA.HeapInterference.Replace

/-! # Failure of the one-name specification statement
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The final heap and the result are unique for every fresh-name parameter. -/
theorem noChoice (n : ℕ) :
    NoChoice (((cell 𝔸 (some n)).wk (A := .base SBase.loc)).wk (A := .unit)) :=
  Proofs.noChoice n

/-- Existentially requiring a fresh name does not alter this postcondition. -/
theorem fresh_post (n : ℕ) :
    let Q := ((cell 𝔸 (some n)).wk (A := .base SBase.loc)).wk (A := .unit)
    (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) = (cell 𝔸 (some n)).wk :=
  Proofs.fresh_post n

/-- The real implementation also has a total typing with a nonblocking effect. -/
theorem write_exact (μ : Mode) (m n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (target 𝔸 n) (write 𝔸 n) (liftA (thr 𝔸) (cell 𝔸 (some m)))
        (Fx.both Fx.detNb Fx.one)) :=
  Proofs.write_exact μ m n

/-- The specification statement has the same partial contract. -/
theorem specification_typed (m n : ℕ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 n) (specification 𝔸 m n) (liftA (thr 𝔸) (cell 𝔸 (some m)))
        (Fx.both Fx.detNb (Fx.both Fx.detNb (Fx.both Fx.none Fx.one)))) :=
  Proofs.specification_typed m n

/-- The fresh-name action follows the release and precedes the refill. -/
theorem den_specification (γ : (model 𝔸).env ctx) (m n : ℕ) :
    (specification 𝔸 m n).den γ = Tree.thrF (giveUp γ.2 (some m)
      (Tree.bind (model 𝔸).new fun _ => takeBack γ.2 (some n) (Tree.ret .unit))) :=
  Proofs.den_specification γ m n

/-- Replacing a total write by its exact specification exposes a new finite observation. -/
theorem replace (m n : ℕ) :
    Counterexample (some m) n (write 𝔸 n) (specification 𝔸 m n) :=
  Proofs.replace m n

end SSA.HeapInterference
