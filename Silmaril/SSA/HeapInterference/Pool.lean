module

public import Silmaril.SSA.HeapInterference.Trees
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

import Silmaril.Proofs.SSA.HeapInterference.Pool

/-! # Refutation by finite coverage
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The competing thread uses only the public address. -/
theorem waiting_support (l : 𝔸) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (waiting l) :=
  Proofs.waiting_support l

/-- Finite coverage separates the trees in the releasing-to-retaining direction. -/
theorem not_refNom (l : 𝔸) (p : Option ℕ) (h : Heap 𝔸) (k c : Code 𝔸)
    (hh : h ∈ (family l p).sat .unit)
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k)
    (hc : ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) {l} c h (waiting l) (holding l)) :
    ¬ (model 𝔸).Mt.RefNom {l} (giveUp l p k) c h :=
  Proofs.not_refNom l p h k c hh hk hc

/-- The releasing pool shows an observation the retaining pool cannot match. -/
theorem not_showsLe (l : 𝔸) (p : Option ℕ) (h : Heap 𝔸) (k c : Code 𝔸)
    (hf : h ∈ (family l p).sat .unit) (hh : supp h ⊆ {l})
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k)
    (hc : Supports (↑({l} : Finset 𝔸) : Set 𝔸) c)
    (no : ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) {l} c h (waiting l) (holding l)) :
    ¬ Pool.ShowsLe (model 𝔸).Mt (thr 𝔸).sem {l}
      (Tree.thrF (giveUp l p k)) (Tree.thrF c) (h, emp) :=
  Proofs.not_showsLe l p h k c hf hh hk hc no

/-- A concrete heap with neither tokens nor obligations inhabits the input assertion. -/
theorem input_mem (l : 𝔸) (p : Option ℕ) :
    ((Heap.single l (.num (p.getD 0)), emp), Obs.none) ∈
      (liftA (thr 𝔸) (cell 𝔸 p)).sat (PUnit.unit, l) :=
  Proofs.input_mem l p

/-- The converse pool bridge detects the release on a token-free singleton input. -/
theorem release_not_poolEq (l : 𝔸) (p : Option ℕ) {r s : Region 𝔸} {k c : Code 𝔸}
    (hr : r.den (PUnit.unit, l) = Tree.thrF (giveUp l p k))
    (hs : s.den (PUnit.unit, l) = Tree.thrF c)
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k)
    (hc : Supports (↑({l} : Finset 𝔸) : Set 𝔸) c)
    (no : ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) {l} c (Heap.single l (.num (p.getD 0)))
      (waiting l) (holding l)) :
    ¬ PoolEqAt r s (liftA (thr 𝔸) (cell 𝔸 p)) :=
  Proofs.release_not_poolEq l p hr hs hk hc no

end SSA.HeapInterference
