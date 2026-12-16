module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.Local

/-! # Exact primitive divergence within one flat tree -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {l m n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ}

/-- No relabelling or abort target can introduce divergence inside a tree. -/
theorem local_iff (ι : Fin l → Fin m) (target : Fin m) (r : Flat p Φ l n) :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env (r.expandTo ι target).erase s) ↔
      LocalDivergence instr prim env r s :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.local_iff ι target r

theorem no_local (r : Flat p Φ l n) : ¬ LocalDivergence instr (fun _ _ _ => False) env r s :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.no_local r

/-- There is no internal CFG divergence inside a binary flat tree. -/
theorem no_internal (r : LambdaSSA.Flat Φ l n) :
    ¬ LambdaSSA.Semantics.Diverges instr (.region env r.erase s) := by
  let target : Fin l := ⟨0, native_labels r⟩
  rw [← LambdaSSA.Semantics.External.Diverges.false_iff, ← Flat.expand_quote .binary target r]
  exact fun h => no_local _ ((local_iff id target _).mp h)

/-- Empty elimination preserves any divergent primitive prefix of the scrutinee. -/
theorem empty_switch_iff (f : Spelling p 0) (a : Operand p Φ n) (arms : Fin 0 → Flat p Φ l (n + 1)) :
    LocalDivergence instr prim env (.switch f a arms) s ↔ OperandDiverges instr prim env a s :=
  ⟨fun h => h.elim id (fun e => e.elim (fun i _ => i.elim0)), Or.inl⟩

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
