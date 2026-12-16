module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Paths
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.Outcomes

/-! # Returns, divergence and the label-free graph -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s t : σ} {z : Value α} {out : Nat}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

/-- Even with extra blocks, every return has the original exit offset,
payload and final state. -/
theorem Padding.eval_iff (d : Padding g h) :
    LambdaSSA.Semantics.Region.Eval instr env h.erase s out z t ↔
      ∃ i, out = i.val ∧ FiniteCFG.Eval instr env g s i z t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.eval_iff d

/-- A deterministic finite return excludes an infinite path. No totality
assumption is needed. An unrelated primitive divergence predicate may still hold. -/
theorem eval_not_forever (hd : LambdaSSA.Semantics.InstrDeterministic instr) {i : Fin e}
    (ret : FiniteCFG.Eval instr env g s i z t) : ¬ RunsForever instr env g s := by
  let d := Padding.expand g (i.natAdd b)
  exact fun run => (d.eval_iff.mpr ⟨i, rfl, ret⟩).not_diverges hd (d.internal_iff.mpr run)

/-- If there were no internal blocks, any external divergence must already
be possible within the written entry. -/
theorem Padding.no_blocks_external_iff {g : FiniteCFG p Φ 0 e n} (d : Padding g h) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env h.erase s) ↔
      LocalDivergence instr prim env g.entry s :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.no_blocks_external_iff d

/-- In particular, the private loop introduced by `FiniteCFG.pad` is unreachable. -/
theorem pad_no_internal (g : FiniteCFG p Φ 0 0 n) :
    ¬ LambdaSSA.Semantics.Diverges instr (.region env g.pad.erase s) :=
  fun h => no_blocks g ((Padding.pad g).internal_iff.mp h)

theorem pad_external_iff (g : FiniteCFG p Φ 0 0 n) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env g.pad.erase s) ↔
      LocalDivergence instr prim env g.entry s :=
  (Padding.pad g).no_blocks_external_iff

/-- Changing the syntactic abort target changes neither kind of may-divergence. -/
theorem target_independent (g : FiniteCFG p Φ b e n) (i j : Fin (b + e)) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env (g.expand i).erase s) ↔
      LambdaSSA.Semantics.External.Diverges instr prim (.region env (g.expand j).erase s) :=
  (Padding.expand g i).external_iff.trans (Padding.expand g j).external_iff.symm

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
