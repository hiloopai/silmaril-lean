module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Defs
import Silmaril.Proofs.SSA.BasePreservation.AllocationCongruence.Expansion

/-! # Allocation congruence on fresh replies only

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence
open Nom Ref SSA.Std SepAlg BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
local notation "Md" => model N
local notation "Eff" => HeapTypicality.effects N

variable {j : Site.J N}

/-- The smaller extension preserves every derivation in the empty table. -/
theorem of_base (h : Proven j) : WithAlloc j :=
  Proofs.embed h

/-- The full heap table accepts every derivation using only typed allocation expansion. -/
theorem to_heap (h : WithAlloc j) : WithHeap j :=
  Proofs.heap h

/-- Soundness in the original machine, including substitutions and frames of the schema. -/
theorem sound (h : WithAlloc j) : j.Valid :=
  RuleCorrespondence.base_sound (to_heap h)

variable {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r s : RTm (model N) (Addr :: Γ) l .reg} {v : Tm sig .pure Γ (.base .val)}

/-- A partial typing on fresh replies suffices for **both** spellings in the empty table. -/
theorem endpoints (d : Proven (.reg .part L.wk r (post v P) Fx.none)) :
    Proven (.reg .part L (.op .alloc v r) P Fx.none) ∧ Proven (.reg .part L (expand v r) P Fx.none) :=
  Proofs.endpoints d

/-- Lift a fresh-reply equation between the expanded programs, with any axiom table. -/
theorem via_expansion {S : Specs Md} (d : Der S Eff (.eqReg L.wk r s (post v P))) :
    Der S Eff (.eqReg L (expand v r) (expand v s) P) :=
  Proofs.via_expansion d

/-- Obtain the written heap equation from a single syntactic typing of the continuation. -/
theorem expand_eq (d : Proven (.reg .part L.wk r (post v P) Fx.none)) :
    WithAlloc (.eqReg L (.op .alloc v r) (expand v r) P) :=
  Proofs.expand_eq d

/-- A base tail equation lifts using only separately typed allocation expansions. -/
theorem typed_fresh (h : Proven (.eqReg L.wk r s (post v P))) :
    WithAlloc (.eqReg L (.op .alloc v r) (.op .alloc v s) P) :=
  Proofs.typed_fresh h

/-- Fresh allocation congruence in the full heap table. The tail equation may itself
use all heap schemas. There are no additional endpoint or effect premises. -/
theorem heap_fresh (d : WithHeap (.eqReg L.wk r s (post v P))) :
    WithHeap (.eqReg L (.op .alloc v r) (.op .alloc v s) P) :=
  Proofs.heap_fresh d

end SSA.BasePreservation.AllocationCongruence
