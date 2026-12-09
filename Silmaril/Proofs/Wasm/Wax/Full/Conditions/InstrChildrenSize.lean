module

public import Silmaril.Wasm.Wax.Full.Conditions.InstrItemsSize

@[expose] public section

/-! # Proofs: every `instrChildren` child is strictly smaller

One `cases` over the 67 `InstrDesc` constructors. Each case rewrites with the generated
`InstrDesc.<ctor>.sizeOf_spec` lemma, which already gives nested fields ordinary `sizeOf`,
so no generated nested `_sizeOf_N` recursor is unfolded. It then splits the membership
disjunctions and closes each branch with one container-descent helper and `omega`.
`tryCatch` arms are destructured in place: a helper stated with its own
`fun | .mk _ _ _ b => b.desc` would carry a different matcher from `instrChildren`'s. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.InstrChildrenSize

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem option_toList_mem_sizeOf_lt {α : Type} [SizeOf α] {o : Option α} {a : α}
    (h : a ∈ o.toList) : sizeOf a < sizeOf o := by
  cases o with
  | none => simp at h
  | some x => simp at h; subst h; exact option_some_sizeOf_lt a

theorem list_filterMap_snd_mem_sizeOf_lt {α β : Type} [SizeOf α] [SizeOf β]
    {l : List (α × Option β)} {b : β} (h : b ∈ l.filterMap (·.2)) :
    sizeOf b < sizeOf l := by
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨a, o⟩, hmem, ho⟩
  simp only at ho; subst ho
  exact Nat.lt_trans (option_some_sizeOf_lt b)
    (Nat.lt_trans (pair_snd_sizeOf_lt a (some b)) (List.sizeOf_lt_of_mem hmem))

theorem list_flatMap_snd_located_mem_sizeOf_lt {α β : Type} [SizeOf α] [SizeOf β]
    {l : List (α × Located (List β))} {b : β} (h : b ∈ l.flatMap (·.2.desc)) :
    sizeOf b < sizeOf l := by
  rw [List.mem_flatMap] at h
  rcases h with ⟨⟨a, body⟩, hmem, hb⟩
  exact Nat.lt_trans (located_list_mem_sizeOf_lt body hb)
    (Nat.lt_trans (pair_snd_sizeOf_lt a body) (List.sizeOf_lt_of_mem hmem))

theorem instrChildren_sizeOf_lt_desc {d : InstrDesc Loc} {i : Instr Loc}
    (h : i ∈ instrChildren d) : sizeOf i < sizeOf d := by
  cases d <;>
    simp only [instrChildren, List.mem_append, List.mem_singleton, List.not_mem_nil] at h <;>
    simp only [InstrDesc.block.sizeOf_spec, InstrDesc.loop.sizeOf_spec,
      InstrDesc.while_.sizeOf_spec,
      InstrDesc.if_.sizeOf_spec, InstrDesc.tryTable.sizeOf_spec, InstrDesc.try_.sizeOf_spec,
      InstrDesc.tryCatch.sizeOf_spec, InstrDesc.set.sizeOf_spec, InstrDesc.tee.sizeOf_spec,
      InstrDesc.call.sizeOf_spec, InstrDesc.tailCall.sizeOf_spec,
      InstrDesc.labelled.sizeOf_spec, InstrDesc.cast.sizeOf_spec,
      InstrDesc.castDesc.sizeOf_spec, InstrDesc.test.sizeOf_spec, InstrDesc.nonNull.sizeOf_spec,
      InstrDesc.struct.sizeOf_spec, InstrDesc.structDesc.sizeOf_spec,
      InstrDesc.structDefaultDesc.sizeOf_spec, InstrDesc.structGet.sizeOf_spec,
      InstrDesc.getDescriptor.sizeOf_spec, InstrDesc.structSet.sizeOf_spec,
      InstrDesc.array.sizeOf_spec, InstrDesc.arrayDefault.sizeOf_spec,
      InstrDesc.arrayFixed.sizeOf_spec, InstrDesc.arraySegment.sizeOf_spec,
      InstrDesc.arrayGet.sizeOf_spec, InstrDesc.arraySet.sizeOf_spec,
      InstrDesc.binOp.sizeOf_spec, InstrDesc.unOp.sizeOf_spec, InstrDesc.let_.sizeOf_spec,
      InstrDesc.br.sizeOf_spec, InstrDesc.brIf.sizeOf_spec, InstrDesc.brTable.sizeOf_spec,
      InstrDesc.dispatch.sizeOf_spec, InstrDesc.match_.sizeOf_spec,
      InstrDesc.brOnNull.sizeOf_spec, InstrDesc.brOnNonNull.sizeOf_spec,
      InstrDesc.brOnCast.sizeOf_spec, InstrDesc.brOnCastFail.sizeOf_spec,
      InstrDesc.brOnCastDescEq.sizeOf_spec, InstrDesc.brOnCastDescEqFail.sizeOf_spec,
      InstrDesc.throw.sizeOf_spec, InstrDesc.throwRef.sizeOf_spec,
      InstrDesc.contNew.sizeOf_spec, InstrDesc.contBind.sizeOf_spec,
      InstrDesc.suspend.sizeOf_spec, InstrDesc.resume.sizeOf_spec,
      InstrDesc.resumeThrow.sizeOf_spec, InstrDesc.resumeThrowRef.sizeOf_spec,
      InstrDesc.switch.sizeOf_spec, InstrDesc.on.sizeOf_spec, InstrDesc.return_.sizeOf_spec,
      InstrDesc.sequence.sizeOf_spec, InstrDesc.select.sizeOf_spec,
      InstrDesc.ifAnnotation.sizeOf_spec] <;>
    repeat' (refine Or.elim h (fun h => ?_) (fun h => ?_))
  all_goals first
    | (subst h; omega)
    | (have := located_list_mem_sizeOf_lt _ h; omega)
    | (have := List.sizeOf_lt_of_mem h; omega)
    | (have := option_toList_mem_sizeOf_lt h; omega)
    | (have := option_located_list_mem_sizeOf_lt _ h; omega)
    | (have := list_filterMap_snd_mem_sizeOf_lt h; omega)
    | (have := list_flatMap_snd_located_mem_sizeOf_lt h; omega)
    | (rw [List.mem_flatMap] at h
       obtain ⟨⟨tag, ref, types, body⟩, hmem, hi⟩ := h
       have := located_list_mem_sizeOf_lt body hi
       have := tryCatchArm_body_sizeOf_lt tag ref types body
       have := List.sizeOf_lt_of_mem hmem
       omega)

theorem instrChildren_sizeOf_lt {d : InstrDesc Loc} {info : Loc} {hints : Hints}
    {i : Instr Loc} (h : i ∈ instrChildren d) : sizeOf i < sizeOf (Instr.mk d info hints) := by
  have := instrChildren_sizeOf_lt_desc h
  rw [Instr.mk.sizeOf_spec]
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.InstrChildrenSize
