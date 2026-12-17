module

public import Silmaril.SSA.BasePreservation.Escape.Defs
public import Silmaril.SSA.RuleCorrespondence.HeapRules

/-! # Fresh allocation and the typed expansion equation

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence
open Nom Ref SSA.Std SepAlg BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
local notation "Md" => model N
local notation "Eff" => HeapTypicality.effects N

/-- Postcondition of fresh action typing, including the caller's entire precondition. -/
def post (v : Tm sig .pure Γ (.base .val)) (P : Assn Md Γ) : Assn Md (Addr :: Γ) :=
  ((((specs N).sp .alloc).postAt v .unit).star P.wk).and .fresh

/-- The right side of the heap equation allocNew. -/
def expand (v : Tm sig .pure Γ (.base .val)) (r : RTm Md (Addr :: Γ) l .reg) : RTm Md Γ l .reg :=
  .new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)

/-- Only allocation expansion, with derivations of both endpoint typings in the empty table. -/
inductive Expansion (L : LTyR Md Γ l) : RTm Md Γ l .reg → RTm Md Γ l .reg → Assn Md Γ → Prop
  | allocNew {v : Tm sig .pure Γ (.base .val)} {r : RTm Md (Addr :: Γ) l .reg} {P : Assn Md Γ}
      (a : Proven (.reg .part L (.op .alloc v r) P Fx.none))
      (b : Proven (.reg .part L (expand v r) P Fx.none)) :
      Expansion L (.op .alloc v r) (expand v r) P

/-- Keep the five contracts. Admit only the separately typed allocNew instances. -/
def allocSpecs (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with ax := Expansion }

/-- Use only typed allocation expansion as a region axiom. -/
abbrev WithAlloc {N : Type} [DecidableEq N] [Infinite N] := Der (allocSpecs N) (HeapTypicality.effects N)

/-- Use all the heap schemas of RuleCorrespondence.baseSpecs. -/
abbrev WithHeap {N : Type} [DecidableEq N] [Infinite N] :=
  Der (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N)

end SSA.BasePreservation.AllocationCongruence
