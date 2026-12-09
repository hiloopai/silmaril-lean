module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Children

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

open Silmaril.Wasm.Wax.Full

theorem pair_snd_sizeOf_lt {α β : Type} [SizeOf α] [SizeOf β]
    (a : α) (b : β) : sizeOf b < sizeOf (a, b) := by
  change sizeOf b < (a, b)._sizeOf_1
  rw [Prod._sizeOf_1.eq_1]
  simp
  omega

/-! Reusable wrapper and membership descent facts for a future total `instrItems` proof. -/

theorem located_desc_sizeOf_lt {α : Type} [SizeOf α] (x : Located α) :
    sizeOf x.desc < sizeOf x := by
  cases x
  simp
  omega

theorem located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Located (List α)) {a : α} (h : a ∈ block.desc) :
    sizeOf a < sizeOf block :=
  Nat.lt_trans (List.sizeOf_lt_of_mem h) (located_desc_sizeOf_lt block)

theorem instr_block_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.block label typ block) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.block.sizeOf_spec]
  omega

theorem instr_block_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.block label typ block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_block_payload_sizeOf_lt label typ block info hints)

theorem instr_tryTable_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (catches : List Catch) (block : Located (List (Instr Loc)))
    (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.tryTable label typ catches block) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.tryTable.sizeOf_spec]
  omega

theorem instr_tryTable_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (catches : List Catch) (block : Located (List (Instr Loc)))
    (info : Loc) (hints : Hints) {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.tryTable label typ catches block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_tryTable_payload_sizeOf_lt label typ catches block info hints)

theorem instr_try_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc)))
    (catches : List (Ident × Located (List (Instr Loc))))
    (catchAll : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.try_ label typ block catches catchAll) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.try_.sizeOf_spec]
  omega

theorem instr_try_catch_flatMap_child_sizeOf_lt
    (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc)))
    (catches : List (Ident × Located (List (Instr Loc))))
    (catchAll : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    {i : Instr Loc}
    (h : i ∈ catches.flatMap (·.2.desc)) :
    sizeOf i < sizeOf (Instr.mk (.try_ label typ block catches catchAll) info hints) := by
  rw [List.mem_flatMap] at h
  rcases h with ⟨⟨name, body⟩, hcatch, hi⟩
  have hi_body := located_list_mem_sizeOf_lt body hi
  have hi_pair := pair_snd_sizeOf_lt name body
  have hi_catches := List.sizeOf_lt_of_mem hcatch
  have hparent : sizeOf catches <
      sizeOf (Instr.mk (.try_ label typ block catches catchAll) info hints) := by
    rw [Instr.mk.sizeOf_spec, InstrDesc.try_.sizeOf_spec]
    omega
  exact Nat.lt_trans hi_body (Nat.lt_trans hi_pair (Nat.lt_trans hi_catches hparent))

theorem instr_try_catchAll_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc)))
    (catches : List (Ident × Located (List (Instr Loc))))
    (catchAll : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    (caught : Located (List (Instr Loc))) (h : catchAll = some caught) :
    sizeOf caught < sizeOf (Instr.mk (.try_ label typ block catches catchAll) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.try_.sizeOf_spec, h]
  have hs : sizeOf caught < sizeOf (some caught) := by
    change sizeOf caught < (some caught)._sizeOf_1
    rw [Option._sizeOf_1.eq_1]
    simp
  omega

theorem instr_tryCatch_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (arms : List (TryCatchArm Loc))
    (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.tryCatch label typ block arms) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.tryCatch.sizeOf_spec]
  omega

theorem tryCatchArm_body_sizeOf_lt (tag : Option Ident) (ref : Bool) (types : List ValType)
    (body : Located (List (Instr Loc))) :
    sizeOf body < sizeOf (TryCatchArm.mk tag ref types body) := by
  rw [TryCatchArm.mk.sizeOf_spec]
  omega

/-- Descent into a `tryCatch` arm body. The arm is taken destructured rather than through a
`flatMap (fun | .mk _ _ _ b => b.desc)` hypothesis: each such lambda elaborates to its own
matcher, so a lemma stated with one does not apply to `instrChildren`'s. After
`List.mem_flatMap` and `rcases` on the arm, `instrChildren`'s matcher reduces by iota. -/
theorem instr_tryCatch_arm_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (arms : List (TryCatchArm Loc))
    (info : Loc) (hints : Hints) (tag : Option Ident) (ref : Bool) (types : List ValType)
    (body : Located (List (Instr Loc))) (harm : TryCatchArm.mk tag ref types body ∈ arms)
    {i : Instr Loc} (hi : i ∈ body.desc) :
    sizeOf i < sizeOf (Instr.mk (.tryCatch label typ block arms) info hints) := by
  have hi_body := located_list_mem_sizeOf_lt body hi
  have hi_arm := tryCatchArm_body_sizeOf_lt tag ref types body
  have hi_arms := List.sizeOf_lt_of_mem harm
  have hparent : sizeOf arms <
      sizeOf (Instr.mk (.tryCatch label typ block arms) info hints) := by
    rw [Instr.mk.sizeOf_spec, InstrDesc.tryCatch.sizeOf_spec]
    omega
  exact Nat.lt_trans hi_body (Nat.lt_trans hi_arm (Nat.lt_trans hi_arms hparent))

theorem instr_tryCatch_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (arms : List (TryCatchArm Loc))
    (info : Loc) (hints : Hints) {i : Instr Loc}
    (h : i ∈ instrChildren (InstrDesc.tryCatch label typ block arms)) :
    sizeOf i < sizeOf (Instr.mk (.tryCatch label typ block arms) info hints) := by
  simp only [instrChildren, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨⟨tag, ref, types, body⟩, harm, hi⟩
  · exact Nat.lt_trans (located_list_mem_sizeOf_lt block h)
      (instr_tryCatch_payload_sizeOf_lt label typ block arms info hints)
  · exact instr_tryCatch_arm_child_sizeOf_lt label typ block arms info hints
      tag ref types body harm hi

theorem instr_match_arm_flatMap_child_sizeOf_lt
    (scrutinee : Instr Loc) (arms : List (MatchPattern × Located (List (Instr Loc))))
    (default : Located (List (Instr Loc))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ arms.flatMap (·.2.desc)) :
    sizeOf i < sizeOf (Instr.mk (.match_ scrutinee arms default) info hints) := by
  rw [List.mem_flatMap] at h
  rcases h with ⟨⟨pat, body⟩, harm, hi⟩
  have hi_body := located_list_mem_sizeOf_lt body hi
  have hi_pair := pair_snd_sizeOf_lt pat body
  have hi_arms := List.sizeOf_lt_of_mem harm
  have hparent : sizeOf arms <
      sizeOf (Instr.mk (.match_ scrutinee arms default) info hints) := by
    rw [Instr.mk.sizeOf_spec, InstrDesc.match_.sizeOf_spec]
    omega
  exact Nat.lt_trans hi_body (Nat.lt_trans hi_pair (Nat.lt_trans hi_arms hparent))

theorem instr_match_default_payload_sizeOf_lt
    (scrutinee : Instr Loc) (arms : List (MatchPattern × Located (List (Instr Loc))))
    (default : Located (List (Instr Loc))) (info : Loc) (hints : Hints) :
    sizeOf default < sizeOf (Instr.mk (.match_ scrutinee arms default) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.match_.sizeOf_spec]
  omega

theorem instr_match_child_sizeOf_lt
    (scrutinee : Instr Loc) (arms : List (MatchPattern × Located (List (Instr Loc))))
    (default : Located (List (Instr Loc))) (info : Loc) (hints : Hints) {i : Instr Loc}
    (h : i ∈ instrChildren (InstrDesc.match_ scrutinee arms default)) :
    sizeOf i < sizeOf (Instr.mk (.match_ scrutinee arms default) info hints) := by
  simp only [instrChildren, List.mem_append, List.mem_singleton] at h
  rcases h with (rfl | h) | h
  · rw [Instr.mk.sizeOf_spec, InstrDesc.match_.sizeOf_spec]
    omega
  · exact instr_match_arm_flatMap_child_sizeOf_lt scrutinee arms default info hints h
  · exact Nat.lt_trans (located_list_mem_sizeOf_lt default h)
      (instr_match_default_payload_sizeOf_lt scrutinee arms default info hints)

theorem instr_ifAnnotation_then_payload_sizeOf_lt (cond : Cond)
    (thenBody : Located (List (Instr Loc)))
    (elseBody : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints) :
    sizeOf thenBody <
      sizeOf (Instr.mk (.ifAnnotation cond thenBody elseBody) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.ifAnnotation.sizeOf_spec]
  omega

theorem instr_ifAnnotation_else_payload_sizeOf_lt (cond : Cond)
    (thenBody : Located (List (Instr Loc)))
    (elseBody : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    (elseBody' : Located (List (Instr Loc))) (h : elseBody = some elseBody') :
    sizeOf elseBody' <
      sizeOf (Instr.mk (.ifAnnotation cond thenBody elseBody) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.ifAnnotation.sizeOf_spec, h]
  have hs : sizeOf elseBody' < sizeOf (some elseBody') := by
    change sizeOf elseBody' < (some elseBody')._sizeOf_1
    rw [Option._sizeOf_1.eq_1]
    simp
  omega

theorem option_located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Option (Located (List α))) {a : α}
    (h : a ∈ (block.map (·.desc)).getD []) :
    sizeOf a < sizeOf block := by
  cases block with
  | none => simp at h
  | some block =>
    simpa [Nat.add_comm] using Nat.lt_succ_of_lt (located_list_mem_sizeOf_lt block h)

theorem option_some_sizeOf_lt {α : Type} [SizeOf α] (x : α) :
    sizeOf x < sizeOf (some x) := by
  change sizeOf x < (some x)._sizeOf_1
  rw [Option._sizeOf_1.eq_1]
  simp

theorem instr_loop_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.loop label typ block) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.loop.sizeOf_spec]
  omega

theorem instr_loop_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.loop label typ block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_loop_payload_sizeOf_lt label typ block info hints)

theorem instr_if_then_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints) :
    sizeOf thenBlock <
      sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.if_.sizeOf_spec]
  omega

theorem instr_if_condition_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints) :
    sizeOf cond < sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.if_.sizeOf_spec]
  omega

theorem instr_if_then_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ thenBlock.desc) :
    sizeOf i < sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt thenBlock h)
    (instr_if_then_payload_sizeOf_lt label typ cond thenBlock elseBlock info hints)

theorem instr_if_else_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ (elseBlock.map (·.desc)).getD []) :
    sizeOf i < sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) := by
  cases elseBlock with
  | none => simp at h
  | some elseBlock =>
    have hi := located_list_mem_sizeOf_lt elseBlock h
    have hp : sizeOf elseBlock <
        sizeOf (Instr.mk (.if_ label typ cond thenBlock (some elseBlock)) info hints) := by
      rw [Instr.mk.sizeOf_spec, InstrDesc.if_.sizeOf_spec]
      have hs := option_some_sizeOf_lt elseBlock
      omega
    exact Nat.lt_trans hi hp

end Silmaril.Wasm.Wax.Full.Conditions
