module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTokNamed.Std.TokNamed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TokNamed.lean
   Revision cd7d3314710bc0bb2a140bbb4a6c12b79718d731. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Std

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A permutation fixing the formula body fixes the tokens of any satisfying part. -/
theorem Body.toks_smul (π : FinPerm 𝔸) : (φ : Body 𝔸) → π • φ = φ →
    ∀ p : Part 𝔸 (Heap 𝔸) (Fml 𝔸), p ∈ φ.sem → π • p.2 = p.2 :=
  Proofs.Body.toks_smul π

variable (𝔸) in
/-- Standard SC formulas bound the names occurring in the tokens they describe. -/
theorem tokNamed : Pool.TokNamed (Designated.SC.Std.thr 𝔸).sem := fun φ p hp =>
  supp_subset fun π hπ =>
    Body.toks_smul π φ.body (congrArg Fml.body (supp_supports (𝔸 := 𝔸) φ π hπ)) p hp

omit [Infinite 𝔸] in
/-- Fixing the addresses of a heap permits renaming its values beside an unchanged frame. -/
theorem heap_valSwap : Pool.ValSwap (W := Heap 𝔸) Heap.dom :=
  Proofs.heap_valSwap

end SSA.Std

namespace SSA.SC.Std
export _root_.SSA.Std (tokNamed heap_valSwap)
end SSA.SC.Std

namespace SSA.SC.Std.Body
export _root_.SSA.Std.Body (toks_smul)
end SSA.SC.Std.Body
