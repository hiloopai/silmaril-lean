module

public import Silmaril.SSA.BaseS7.Commute.Defs

/-! New Silmaril proofs for Neel Krishnaswami's base commute rule.
See NOTICES/KrishnaswamiSSA. -/

public section
noncomputable section

namespace SSA.BaseS7.Commute.Proofs

open Nom Ref SSA.Std SepAlg HeapTypicality
open Silmaril.SSA.MorphismCompleteness
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

local notation "G" => system N
local notation "E" => effects N

/-- The machine's two possible results both leave the input heap intact.
Adapted from Krishnaswami's Std.chSpec_valid. -/
private theorem choice_valid : (choiceSpec N).Valid False := by
  intro (t : PUnit) b h hh g w hj
  have post (x : PUnit ⊕ PUnit) : h ∈ (choiceSpec N).post t b x := by
    cases b with
    | inl => exact trivial
    | inr => exact hh
  refine ⟨_, SSA.Std.step_ch t w, Set.nonempty_iff_ne_empty.mp ⟨_, Or.inl rfl⟩, ?_⟩
  have hs (x : PUnit ⊕ PUnit) : supp (𝔸 := N) (x, h) ⊆
      supp (𝔸 := N) t ∪ supp b ∪ supp h ∪ ∅ := by
    rw [supp_prod, supp_choice, Finset.empty_union, Finset.union_empty]
    exact Finset.subset_union_right
  rintro o (rfl | rfl) <;> exact ⟨∅, _, h, w, rfl, Finset.disjoint_empty_left _, hj, post _, hs _, False.elim⟩

theorem valid (f : SEOp) : ((contracts N).sp f).Valid ((contracts N).fresh f) := by
  cases f with
  | ch => exact valid_imp choice_valid (fun e => by cases e)
  | _ => exact specs_valid _

private theorem rule_valid {L : LTyR (standard N).model Γ l} {P : Assn (standard N).model Γ}
    {r s : RTm (standard N).model Γ l .reg}
    (rule : CellRules.Rule (standard N) (Allocation.standardCells N) (contracts N) P r s)
    (hr : TypReg L r P) (hs : TypReg L s P) : EqReg L r s P := by
  cases rule with
  | commute f g v u e e' r hp =>
    exact ⟨validReg_none_iff.mpr hr, validReg_none_iff.mpr hs,
      CellRules.commute equivariant noInvent Heap.w1 valid (LocalOutcomes.standard_i9 valid) f g v u e e' r hp⟩
  | read | writeSame => exact RuleCorrespondence.heap_valid (by constructor; assumption) hr hs
  | _ => exact RuleCorrespondence.heap_valid (by constructor) hr hs

theorem sound {H : EffAlg (model N)} {j : Judg (model N) H} (d : Der G H j) : j.Valid := by
  refine Der.sound (Sg := G) equivariant noInvent Heap.w1 SSA.Std.w2 valid ?_ d
  rintro Γ k L r s P ⟨rule, hr, hs⟩
  exact rule_valid rule hr hs

end SSA.BaseS7.Commute.Proofs
