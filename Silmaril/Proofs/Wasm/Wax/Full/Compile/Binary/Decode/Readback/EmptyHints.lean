module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.ModuleMetadata

@[expose] public section

/-! # Empty hint records do not change the writer's bytes

A hint record whose hints are all absent (`{}`) has no payload in any `metadata.code.*`
section, so the writer's bytes do not see it. `outputBytes_dropEmptyHints` proves this for
`dropEmptyHints`, which removes such records from every code-metadata entry:

1. **Attaching** (`attachHints_filtH`). Attaching the filtered hints to a hint-free body
   gives the body attached with all hints, without its `hinted {}` wrappers (`stripEmpty`).
   With distinct ordinals, the filtered hint at an ordinal is the hint there unless it is
   empty (`hintAt_filtH`), and the ordinal count does not depend on the hints.
2. **Writing** (`codeBody_stripEmpty`). On the hinted fragment (`HFits`), the writer emits
   the same bytes for a body and for its stripped form, and the hint table of the stripped
   form is the original table without its empty entries (`SE`).
3. **The output.** The writer's sections see a body's hints only through `hintPayloads`, which
   skips empty hints, and its code section sees only the bytes (`output_eqH`).

`decodeModule_outputBytes_code'` then drops the condition that hints are not empty from
`decodeModule_outputBytes_code`, applied to `dropEmptyHints o`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Empty hints -/

/-- A hint list without its empty hints. -/
def filtH (E : List (Nat × Hints Nat)) : List (Nat × Hints Nat) := E.filter (·.2 != {})

/-- A writer state whose hint table has lost its empty hints. -/
def filtO (o : Out) : Out := { o with hints := (filtH o.hints.toList).toArray }

@[simp] theorem filtH_nil : filtH [] = [] := rfl

theorem filtH_append (A B : List (Nat × Hints Nat)) : filtH (A ++ B) = filtH A ++ filtH B :=
  List.filter_append ..

theorem filtH_shiftH (p : Nat) (E : List (Nat × Hints Nat)) :
    filtH (shiftH p E) = shiftH p (filtH E) := by
  simp [filtH, shiftH, List.filter_map, Function.comp_def]

theorem filtH_cons (n : Nat) (h : Hints Nat) (E : List (Nat × Hints Nat)) :
    filtH ((n, h) :: E) = if h = {} then filtH E else (n, h) :: filtH E := by
  by_cases hh : h = {} <;> simp [filtH, hh]

mutual
/-- Remove the `hinted {}` wrappers of an instruction, at any depth. -/
def stripEmptyI : BInstr → BInstr
  | .hinted h j => if h = {} then stripEmptyI j else .hinted h (stripEmptyI j)
  | .block l t b => .block l t (stripEmpty b)
  | .loop l t b => .loop l t (stripEmpty b)
  | .if l t a e => .if l t (stripEmpty a) (stripEmpty e)
  | .tryTable l t cs b => .tryTable l t cs (stripEmpty b)
  | .try l t b cs ca => .try l t (stripEmpty b) (stripEmptyC cs) (stripEmptyO ca)
  | j => j
/-- Remove the `hinted {}` wrappers of an instruction sequence. -/
def stripEmpty : List BInstr → List BInstr
  | [] => []
  | i :: is => stripEmptyI i :: stripEmpty is
def stripEmptyC : List (Nat × List BInstr) → List (Nat × List BInstr)
  | [] => []
  | (t, b) :: cs => (t, stripEmpty b) :: stripEmptyC cs
def stripEmptyO : Option (List BInstr) → Option (List BInstr)
  | none => none
  | some b => some (stripEmpty b)
end

theorem stripEmptyI_leaf {j : BInstr} (h : structuredInstr j = false) : stripEmptyI j = j := by
  unfold stripEmptyI
  split <;> simp_all [structuredInstr]

/-! ## Attaching the filtered hints -/

theorem hintAt_cons (k : Nat) (h : Hints Nat) (t : List (Nat × Hints Nat)) (n : Nat) :
    hintAt ((k, h) :: t) n = if k = n then some h else hintAt t n := by
  by_cases e : k = n <;> simp [hintAt, e]

theorem hintAt_filtH : ∀ {hs : List (Nat × Hints Nat)}, (hs.map (·.1)).Nodup → ∀ n,
    hintAt (filtH hs) n = (hintAt hs n).filter (· != {})
  | [], _, _ => rfl
  | (k, h) :: t, hd, n => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have ih := hintAt_filtH hd.2 n
    rw [filtH_cons]
    by_cases hkn : k = n
    · subst hkn
      have ht : hintAt t k = none := by
        simp only [hintAt, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
        intro x hx e
        exact hd.1 (List.mem_map.mpr ⟨x, hx, e⟩)
      by_cases hh : h = {}
      · simp [hh, ih, ht, hintAt_cons, Option.filter]
      · simp [hh, hintAt_cons, Option.filter]
    · by_cases hh : h = {} <;> simp [hh, ih, hintAt_cons, hkn]

theorem stripEmpty_wrap {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup) (n : Nat)
    (j : BInstr) :
    (match hintAt (filtH hs) n with
      | some h => (.hinted h (stripEmptyI j) : BInstr)
      | none => stripEmptyI j) =
      stripEmptyI (match hintAt hs n with
        | some h => .hinted h j
        | none => j) := by
  rw [hintAt_filtH hd]
  cases hintAt hs n with
  | none => rfl
  | some h => by_cases hh : h = {} <;> simp [hh, stripEmptyI, Option.filter]

mutual
theorem attachInstr_filtH {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup) :
    ∀ (i : BInstr) (n : Nat), HintFree.instr i = true →
      attachInstr (filtH hs) i n = (stripEmptyI (attachInstr hs i n).1, (attachInstr hs i n).2)
  | .block l t b, n, hf => by
      simp only [HintFree.instr] at hf
      simp only [attachInstr, attachList_filtH hd b (n + 1) hf]
      rcases attachList hs b (n + 1) with ⟨b', k⟩
      exact congrArg (·, k) (stripEmpty_wrap hd n (.block l t b'))
  | .loop l t b, n, hf => by
      simp only [HintFree.instr] at hf
      simp only [attachInstr, attachList_filtH hd b (n + 1) hf]
      rcases attachList hs b (n + 1) with ⟨b', k⟩
      exact congrArg (·, k) (stripEmpty_wrap hd n (.loop l t b'))
  | .if l t a e, n, hf => by
      simp only [HintFree.instr, Bool.and_eq_true] at hf
      simp only [attachInstr, attachList_filtH hd a (n + 1) hf.1]
      rcases attachList hs a (n + 1) with ⟨a', k⟩
      simp only [attachList_filtH hd e k hf.2]
      rcases attachList hs e k with ⟨e', k'⟩
      exact congrArg (·, k') (stripEmpty_wrap hd n (.if l t a' e'))
  | .tryTable l t cs b, n, hf => by
      simp only [HintFree.instr] at hf
      simp only [attachInstr, attachList_filtH hd b (n + 1) hf]
      rcases attachList hs b (n + 1) with ⟨b', k⟩
      exact congrArg (·, k) (stripEmpty_wrap hd n (.tryTable l t cs b'))
  | .try l t b cs ca, n, hf => by
      simp only [HintFree.instr, Bool.and_eq_true] at hf
      simp only [attachInstr, attachList_filtH hd b (n + 1) hf.1.1]
      rcases attachList hs b (n + 1) with ⟨b', k⟩
      simp only [attachCatches_filtH hd cs k hf.1.2]
      rcases attachCatches hs cs k with ⟨cs', k'⟩
      simp only [attachOpt_filtH hd ca k' hf.2]
      rcases attachOpt hs ca k' with ⟨ca', k''⟩
      exact congrArg (·, k'') (stripEmpty_wrap hd n (.try l t b' cs' ca'))
  | .hinted .., _, hf => by simp [HintFree.instr] at hf
  | .unreachable, n, _ | .nop, n, _ | .throw _, n, _ | .throwRef, n, _ | .contNew _, n, _
  | .contBind _ _, n, _ | .suspend _, n, _ | .resume _ _, n, _ | .resumeThrow _ _ _, n, _
  | .resumeThrowRef _ _, n, _ | .switch _ _, n, _ | .br _, n, _ | .brIf _, n, _
  | .brTable _ _, n, _ | .brOnNull _, n, _ | .brOnNonNull _, n, _ | .brOnCast _ _ _, n, _
  | .brOnCastFail _ _ _, n, _ | .brOnCastDescEq _ _ _, n, _ | .brOnCastDescEqFail _ _ _, n, _
  | .return, n, _ | .call _, n, _ | .callRef _, n, _ | .callIndirect _ _, n, _
  | .returnCall _, n, _ | .returnCallRef _, n, _ | .returnCallIndirect _ _, n, _ | .drop, n, _
  | .select _, n, _ | .localGet _, n, _ | .localSet _, n, _ | .localTee _, n, _
  | .globalGet _, n, _ | .globalSet _, n, _ | .load _ _ _, n, _ | .loadS _ _ _ _ _, n, _
  | .store _ _ _, n, _ | .storeS _ _ _ _, n, _ | .atomic _ _ _, n, _ | .atomicFence, n, _
  | .memorySize _, n, _ | .memoryGrow _, n, _ | .memoryFill _, n, _ | .memoryCopy _ _, n, _
  | .memoryInit _ _, n, _ | .dataDrop _, n, _ | .tableGet _, n, _ | .tableSet _, n, _
  | .tableSize _, n, _ | .tableGrow _, n, _ | .tableFill _, n, _ | .tableCopy _ _, n, _
  | .tableInit _ _, n, _ | .elemDrop _, n, _ | .refNull _, n, _ | .refFunc _, n, _
  | .refIsNull, n, _ | .refAsNonNull, n, _ | .refEq, n, _ | .refTest _, n, _ | .refCast _, n, _
  | .refCastDescEq _, n, _ | .refGetDesc _, n, _ | .structNew _, n, _
  | .structNewDefault _, n, _ | .structNewDesc _, n, _ | .structNewDefaultDesc _, n, _
  | .structGet _ _ _, n, _ | .structSet _ _, n, _ | .arrayNew _, n, _ | .arrayNewDefault _, n, _
  | .arrayNewFixed _ _, n, _ | .arrayNewData _ _, n, _ | .arrayNewElem _ _, n, _
  | .arrayGet _ _, n, _ | .arraySet _, n, _ | .arrayLen, n, _ | .arrayFill _, n, _
  | .arrayCopy _ _, n, _ | .arrayInitData _ _, n, _ | .arrayInitElem _ _, n, _ | .refI31, n, _
  | .i31Get _, n, _ | .const _, n, _ | .binOp _, n, _ | .unOp _, n, _ | .add128, n, _
  | .sub128, n, _ | .mulWide _, n, _ | .vecConst _, n, _ | .vecUnOp _, n, _ | .vecBinOp _, n, _
  | .vecTest _, n, _ | .vecShift _, n, _ | .vecBitmask _, n, _ | .vecTernOp _, n, _
  | .vecBitselect, n, _ | .vecLoad _ _ _, n, _ | .vecStore _ _, n, _
  | .vecLoadLane _ _ _ _, n, _ | .vecStoreLane _ _ _ _, n, _ | .vecLoadSplat _ _ _, n, _
  | .vecExtract _ _ _, n, _ | .vecReplace _ _, n, _ | .vecSplat _, n, _ | .vecShuffle _, n, _
  | .i32WrapI64, n, _ | .i64ExtendI32 _, n, _ | .f32DemoteF64, n, _ | .f64PromoteF32, n, _
  | .externConvertAny, n, _ | .anyConvertExtern, n, _ => by
      simp only [attachInstr, hintAt_filtH hd]
      cases hintAt hs n with
      | none => rfl
      | some h => by_cases hh : h = {} <;> simp [hh, Option.filter, stripEmptyI]
theorem attachList_filtH {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup) :
    ∀ (l : List BInstr) (n : Nat), HintFree.list l = true →
      attachList (filtH hs) l n = (stripEmpty (attachList hs l n).1, (attachList hs l n).2)
  | [], _, _ => rfl
  | i :: is, n, hf => by
      simp only [HintFree.list, Bool.and_eq_true] at hf
      simp only [attachList, attachInstr_filtH hd i n hf.1]
      rcases attachInstr hs i n with ⟨i', k⟩
      simp only [attachList_filtH hd is k hf.2]
      rcases attachList hs is k with ⟨is', k'⟩
      rfl
theorem attachCatches_filtH {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup) :
    ∀ (cs : List (Nat × List BInstr)) (n : Nat), HintFree.catches cs = true →
      attachCatches (filtH hs) cs n =
        (stripEmptyC (attachCatches hs cs n).1, (attachCatches hs cs n).2)
  | [], _, _ => rfl
  | (t, b) :: cs, n, hf => by
      simp only [HintFree.catches, Bool.and_eq_true] at hf
      simp only [attachCatches, attachList_filtH hd b n hf.1]
      rcases attachList hs b n with ⟨b', k⟩
      simp only [attachCatches_filtH hd cs k hf.2]
      rcases attachCatches hs cs k with ⟨cs', k'⟩
      rfl
theorem attachOpt_filtH {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup) :
    ∀ (ca : Option (List BInstr)) (n : Nat), HintFree.opt ca = true →
      attachOpt (filtH hs) ca n = (stripEmptyO (attachOpt hs ca n).1, (attachOpt hs ca n).2)
  | none, _, _ => rfl
  | some b, n, hf => by
      simp only [HintFree.opt] at hf
      simp only [attachOpt, attachList_filtH hd b n hf]
      rcases attachList hs b n with ⟨b', k⟩
      rfl
end

/-- **Attaching without the empty hints.** With distinct ordinals, attaching the hints
without the empty ones to a hint-free body gives the attached body without its `hinted {}`
wrappers. -/
theorem attachHints_filtH {hs : List (Nat × Hints Nat)} (hd : (hs.map (·.1)).Nodup)
    {b b' : List BInstr} (hb : HintFree.list b = true) (h : attachHints hs b = .ok b') :
    attachHints (filtH hs) b = .ok (stripEmpty b') := by
  unfold attachHints at h ⊢
  rw [attachList_filtH hd b 0 hb]
  generalize attachList hs b 0 = A at h ⊢
  obtain ⟨b₀, count⟩ := A
  simp only at h ⊢
  have hsub : ((filtH hs).map (·.1)).Sublist (hs.map (·.1)) := (List.filter_sublist).map _
  have hd' := hd.sublist hsub
  split at h
  · cases h
  · rename_i hany
    split at h
    · cases h
    · cases h
      have hany' : ¬ (((filtH hs).map (·.1)).any fun x => decide (x ≥ count)) = true := by
        intro h'
        apply hany
        obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp h'
        exact List.any_eq_true.mpr ⟨x, hsub.subset hx, hx'⟩
      simp [hany', eraseDups_eq_self hd']

/-! ## Writing the stripped body -/

/-- `e'` emits the bytes of `e`, and the hint table of `e` without its empty hints. -/
def SE (e e' : Enc Unit) : Prop := ∃ bs E, EmitsH e bs E ∧ EmitsH e' bs (filtH E)

theorem se_of_emits {e : Enc Unit} {bs : List UInt8} (h : Emits e bs) : SE e e :=
  ⟨bs, [], emitsH_of_emits h, emitsH_of_emits h⟩

theorem se_seq {e₁ e₁' e₂ e₂' : Enc Unit} (h₁ : SE e₁ e₁') (h₂ : SE e₂ e₂') :
    SE (e₁ >>= fun _ => e₂) (e₁' >>= fun _ => e₂') := by
  obtain ⟨b₁, E₁, x₁, y₁⟩ := h₁
  obtain ⟨b₂, E₂, x₂, y₂⟩ := h₂
  refine ⟨b₁ ++ b₂, E₁ ++ shiftH b₁.length E₂, emitsH_seq x₁ x₂, ?_⟩
  rw [filtH_append, filtH_shiftH]
  exact emitsH_seq y₁ y₂

theorem se_hinted (h : Hints Nat) {j : BInstr}
    (hj : SE (Binary.instr j) (Binary.instr (stripEmptyI j))) :
    SE (Binary.instr (.hinted h j)) (Binary.instr (stripEmptyI (.hinted h j))) := by
  obtain ⟨bs, E, e, e'⟩ := hj
  refine ⟨bs, (0, h) :: E, emitsH_hinted h e, ?_⟩
  rw [filtH_cons]
  by_cases hh : h = {}
  · simpa [hh, stripEmptyI] using e'
  · simpa [hh, stripEmptyI] using emitsH_hinted h e'

theorem se_block (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : SE (Binary.instrs b) (Binary.instrs (stripEmpty b))) :
    SE (Binary.instr (.block () ty b)) (Binary.instr (stripEmptyI (.block () ty b))) := by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  have := se_seq (se_of_emits (emits_byte 0x02)) (se_seq (se_of_emits et)
    (se_seq hb (se_of_emits (emits_byte 0x0B))))
  simpa [Binary.instr, stripEmptyI] using this

theorem se_loop (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : SE (Binary.instrs b) (Binary.instrs (stripEmpty b))) :
    SE (Binary.instr (.loop () ty b)) (Binary.instr (stripEmptyI (.loop () ty b))) := by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  have := se_seq (se_of_emits (emits_byte 0x03)) (se_seq (se_of_emits et)
    (se_seq hb (se_of_emits (emits_byte 0x0B))))
  simpa [Binary.instr, stripEmptyI] using this

theorem se_if (ty : Option (BlockType Spelling.binary)) (t e : List BInstr)
    (hty : Fits.blockType ty) (ht : SE (Binary.instrs t) (Binary.instrs (stripEmpty t)))
    (he : SE (Binary.instrs e) (Binary.instrs (stripEmpty e))) :
    SE (Binary.instr (.if () ty t e)) (Binary.instr (stripEmptyI (.if () ty t e))) := by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  cases e with
  | nil =>
    have := se_seq (se_of_emits (emits_byte 0x04)) (se_seq (se_of_emits et)
      (se_seq ht (se_of_emits (emits_byte 0x0B))))
    simpa [Binary.instr, stripEmptyI, stripEmpty] using this
  | cons x xs =>
    have := se_seq (se_of_emits (emits_byte 0x04)) (se_seq (se_of_emits et)
      (se_seq ht (se_seq (se_seq (se_of_emits (emits_byte 0x05)) he)
        (se_of_emits (emits_byte 0x0B)))))
    simpa [Binary.instr, stripEmptyI, stripEmpty] using this

theorem se_tryTable (ty : Option (BlockType Spelling.binary))
    (cs : List (Catch Spelling.binary)) (b : List BInstr) (hty : Fits.blockType ty)
    (hl : cs.length < 2 ^ 32) (hcs : ∀ c ∈ cs, Fits.catchClause c)
    (hb : SE (Binary.instrs b) (Binary.instrs (stripEmpty b))) :
    SE (Binary.instr (.tryTable () ty cs b))
      (Binary.instr (stripEmptyI (.tryTable () ty cs b))) := by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  obtain ⟨bc, ec, -⟩ := rb_vec Binary.catchClause catchClause id cs "catch clause" hl
    fun c hc => rb_catchClause c (hcs c hc)
  have := se_seq (se_of_emits (emits_byte 0x1F)) (se_seq (se_of_emits et)
    (se_seq (se_of_emits ec) (se_seq hb (se_of_emits (emits_byte 0x0B)))))
  simpa [Binary.instr, stripEmptyI] using this

theorem se_try (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (cs : List (Nat × List BInstr)) (ca : Option (List BInstr)) (hty : Fits.blockType ty)
    (hb : SE (Binary.instrs b) (Binary.instrs (stripEmpty b)))
    (hcs : SE (Binary.catches cs) (Binary.catches (stripEmptyC cs)))
    (hca : SE (tryTail ca) (tryTail (stripEmptyO ca))) :
    SE (Binary.instr (.try () ty b cs ca)) (Binary.instr (stripEmptyI (.try () ty b cs ca))) := by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  have := se_seq (se_of_emits (emits_byte 0x06)) (se_seq (se_of_emits et)
    (se_seq hb (se_seq hcs hca)))
  simp only [stripEmptyI]
  unfold Binary.instr
  cases ca <;> simpa [tryTail, stripEmptyO] using this

theorem se_catches_cons {t : Nat} {b : List BInstr} {cs : List (Nat × List BInstr)}
    (ht : t < 2 ^ 32) (hb : SE (Binary.instrs b) (Binary.instrs (stripEmpty b)))
    (hcs : SE (Binary.catches cs) (Binary.catches (stripEmptyC cs))) :
    SE (Binary.catches ((t, b) :: cs)) (Binary.catches (stripEmptyC ((t, b) :: cs))) := by
  have := se_seq (se_of_emits (emits_byte 0x07)) (se_seq
    (se_of_emits (emits_u32 "tag index" ht)) (se_seq hb hcs))
  simpa [Binary.catches, stripEmptyC] using this

theorem se_tryTail_some {b : List BInstr}
    (hb : SE (Binary.instrs b) (Binary.instrs (stripEmpty b))) :
    SE (tryTail (some b)) (tryTail (stripEmptyO (some b))) := by
  have := se_seq (se_of_emits (emits_byte 0x19)) (se_seq hb (se_of_emits (emits_byte 0x0B)))
  simpa [tryTail, stripEmptyO] using this

mutual
theorem se_instr : ∀ {i : BInstr}, HFits.instr i →
    SE (Binary.instr i) (Binary.instr (stripEmptyI i))
  | _, .wrap h hj => se_hinted h (se_core hj)
  | _, .bare hj => se_core hj
theorem se_core : ∀ {j : BInstr}, HFits.core j →
    SE (Binary.instr j) (Binary.instr (stripEmptyI j))
  | _, .leaf hf hs => by
      rw [stripEmptyI_leaf hs]
      obtain ⟨_, _, he, -⟩ := rb_leaf_fits _ hf hs
      exact se_of_emits he
  | _, .block hty hb => se_block _ _ hty (se_instrs hb)
  | _, .loop hty hb => se_loop _ _ hty (se_instrs hb)
  | _, .if hty ht he => se_if _ _ _ hty (se_instrs ht) (se_instrs he)
  | _, .tryTable hty hl hcs hb => se_tryTable _ _ _ hty hl hcs (se_instrs hb)
  | _, .try hty hb hcs hca =>
      se_try _ _ _ _ hty (se_instrs hb) (se_handlers hcs) (se_catchAll hca)
theorem se_instrs : ∀ {l : List BInstr}, HFits.instrs l →
    SE (Binary.instrs l) (Binary.instrs (stripEmpty l))
  | _, .nil => se_of_emits (by simpa [Binary.instrs] using emits_pure)
  | _, .cons hi hl => by
      have := se_seq (se_instr hi) (se_instrs hl)
      simpa [Binary.instrs, stripEmpty] using this
theorem se_handlers : ∀ {cs : List (Nat × List BInstr)}, HFits.handlers cs →
    SE (Binary.catches cs) (Binary.catches (stripEmptyC cs))
  | _, .nil => se_of_emits (by simpa [Binary.catches] using emits_pure)
  | _, .cons ht hb hcs => se_catches_cons ht (se_instrs hb) (se_handlers hcs)
theorem se_catchAll : ∀ {ca : Option (List BInstr)}, HFits.catchAll ca →
    SE (tryTail ca) (tryTail (stripEmptyO ca))
  | _, .none => se_of_emits (by simpa [tryTail] using emits_byte 0x0B)
  | _, .some hb => se_tryTail_some (se_instrs hb)
end

theorem se_expr {e : List BInstr} (hf : HFits.instrs e) :
    SE (Binary.expr e) (Binary.expr (stripEmpty e)) := by
  simpa [Binary.expr] using se_seq (se_instrs hf) (se_of_emits (emits_byte 0x0B))

/-- **A stripped body through the writer.** For a body of the hinted fragment, the writer's
`codeBody` output for the stripped body is the output for the body, without its empty
hints. -/
theorem codeBody_stripEmpty (c : Code) (hn : c.locals.length ≤ maxLocals)
    (hl : ∀ v ∈ c.locals, Fits.valType v) {b' : List BInstr} (hb : HFits.instrs b') :
    ∃ o : Out, Binary.codeBody { c with body := b' } = pure o ∧
      Binary.codeBody { c with body := stripEmpty b' } = pure (filtO o) := by
  obtain ⟨bl, el, -⟩ := rb_locals c.locals hn hl
  obtain ⟨bs, E, e₁, e₂⟩ := se_seq (se_of_emits el) (se_expr hb)
  refine ⟨⟨bs.toArray, E.toArray⟩, eq_pure_of_run fun s => ?_, eq_pure_of_run fun s => ?_⟩
  · have e := e₁ {}
    simp only [Binary.codeBody, Binary.sub, Binary.run]
    simp only [StateT.run] at e ⊢
    rw [e]
    simp [Except.map, pure, StateT.pure, Except.pure]
  · have e := e₂ {}
    simp only [Binary.codeBody, Binary.sub, Binary.run]
    simp only [StateT.run] at e ⊢
    rw [e]
    simp [Except.map, pure, StateT.pure, Except.pure, filtO]

/-! ## The whole output -/

/-- A code-metadata entry without its empty hints. -/
def dropEntry (e : Nat × CodeMetadata) : Nat × CodeMetadata :=
  (e.1, { e.2 with hints := filtH e.2.hints })

theorem dropEmptyHints_code (o : Output) :
    (dropEmptyHints o).metadata.code = o.metadata.code.map dropEntry := by
  simp only [dropEmptyHints]
  apply List.map_congr_left
  rintro ⟨k, c⟩ -
  rfl

theorem cmdOf_dropEntry (md : Metadata) (k : Nat) :
    cmdOf { md with code := md.code.map dropEntry } k =
      { cmdOf md k with hints := filtH (cmdOf md k).hints } := by
  unfold cmdOf
  have hp : ((fun x : Nat × CodeMetadata => x.1 == k) ∘ dropEntry) = fun x => x.1 == k := rfl
  simp only [List.find?_map, hp]
  cases md.code.find? (·.1 == k) <;> rfl

theorem hintPayloads_filtH (hs : List (Nat × Hints Nat)) {g : Hints Nat → Option (List UInt8)}
    (hg : g {} = none) : Binary.hintPayloads (filtH hs) g = Binary.hintPayloads hs g := by
  induction hs with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨n, h⟩ := x
    unfold Binary.hintPayloads at ih ⊢
    rw [filtH_cons]
    by_cases hh : h = {}
    · subst hh
      rw [ite_eq_left_of_eq_true _ _ (eq_self _), ih, List.filterMap_cons]
      simp only [hg, Option.map_none]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh), List.filterMap_cons, List.filterMap_cons, ih]

/-- A writer's `CodeHints` without the empty hints. -/
def dropL (L : CodeHints) : CodeHints := L.map fun x => (x.1, filtH x.2.1, x.2.2)

theorem LW_filtO (base : Nat) {cmd cmd' : Nat → CodeMetadata}
    (hp : ∀ k, (cmd' k).priority = (cmd k).priority) (outs : List Out) :
    LW base cmd' (outs.map filtO) = dropL (LW base cmd outs) := by
  simp [LW, dropL, List.zipIdx_map, hp, filtO]

theorem hintSecs_dropL (L : CodeHints) : hintSecs (dropL L) = hintSecs L := by
  have hE : ∀ g : Hints Nat → Option (List UInt8), g {} = none →
      codeHintEntries (dropL L) g = codeHintEntries L g := by
    intro g hg
    simp only [codeHintEntries, dropL, List.filterMap_map]
    apply List.filterMap_congr
    rintro ⟨fi, hs, p⟩ -
    simp only [Function.comp_apply, hintPayloads_filtH hs hg]
  have hP : codePriorityEntries (dropL L) = codePriorityEntries L := by
    simp only [codePriorityEntries, dropL, List.filterMap_map]
    apply List.filterMap_congr
    rintro ⟨fi, hs, p⟩ -
    rfl
  simp only [hintSecs, hintSectionNames, List.flatMap_cons, List.flatMap_nil, codeHintSection,
    hE Binary.branchPayload rfl, hE Binary.freqPayload rfl, hE Binary.targetsPayload rfl,
    hP]

/-- The writer's code section entry: the size and the bytes of a body. -/
def bodyEnc (o : Out) : Enc Unit := do
  Binary.u32 o.bytes.size "body size"
  Binary.bytes o.bytes.toList

theorem writerSectionsH_filtO (m : Module) (es : List Binary.ImportEntry) (outs : List Out)
    (H : List (Nat × Enc Unit)) :
    writerSectionsH m es (outs.map filtO) H = writerSectionsH m es outs H := by
  have hv : Binary.vec bodyEnc (outs.map filtO) = Binary.vec bodyEnc outs := by
    unfold Binary.vec
    rw [List.length_map]
    congr 1
    funext _
    induction outs with
    | nil => rfl
    | cons a l ih =>
      show (bodyEnc a >>= fun _ => (l.map filtO).forM bodyEnc) =
        (bodyEnc a >>= fun _ => l.forM bodyEnc)
      rw [ih]
  exact congrArg (fun v => writerPre m es ++ H ++ (opt m.code.isEmpty (10, v) ++
    opt m.data.isEmpty (11, Binary.vec Binary.dataSegment m.data))) hv

/-- **Writer invariance.** If the writer's bytes for an output whose payload satisfies
`Fits.module`, with distinct ordinals in each code-metadata entry, exist, then the writer
gives the same bytes for the output without its empty hints. -/
theorem outputBytes_dropEmptyHints (o : Output) (hf : Fits.module o.payload)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup) {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) : Binary.outputBytes (dropEmptyHints o) = .ok b := by
  obtain ⟨m, md, ⟨gs, labels⟩⟩ := o
  simp only at hord hf
  obtain ⟨r, hr, rfl⟩ : ∃ r, (Binary.output ⟨m, md, ⟨gs, labels⟩⟩).run {} =
      .ok ((), r) ∧ b = ⟨r.bytes⟩ := by
    simp only [Binary.outputBytes, Binary.run] at hb
    revert hb
    cases (Binary.output ⟨m, md, ⟨gs, labels⟩⟩).run {} with
    | error e => intro hb; cases hb
    | ok p => intro hb; cases hb; exact ⟨p.2, rfl, rfl⟩
  obtain ⟨es, himp, -⟩ := output_importEntries hr
  simp only at himp
  obtain ⟨hidx, hatt⟩ := output_code_ok hr
  have hnd : ∀ k, ((cmdOf md k).hints.map (·.1)).Nodup := fun k => by
    rcases cmdOf_cases md k with h | ⟨e, he, -, h⟩
    · rw [h]; simp
    · rw [h]; exact hord e he
  -- each body, and its stripped form, through the writer
  let P : Code × Nat → Out → Prop := fun x o => ∃ b',
    attachHints (cmdOf md x.2).hints x.1.body = .ok b' ∧
    Binary.codeBody { x.1 with body := b' } = pure o ∧
    Binary.codeBody { x.1 with body := stripEmpty b' } = pure (filtO o)
  have hP : ∀ x ∈ m.code.zipIdx, ∃ o, P x o := by
    intro x hx
    have hc := hf.code x.1 (mem_of_mem_zipIdx (k := x.2) hx)
    obtain ⟨b', ha⟩ := hatt x hx (hasHints_false (hintFree_list _ hc.2.2))
    obtain ⟨o, h₁, h₂⟩ := codeBody_stripEmpty x.1 hc.1 hc.2.1 (hfits_attachHints hc.2.2 ha)
    exact ⟨o, b', ha, h₁, h₂⟩
  classical
  let g : Code × Nat → Out := fun x => if h : ∃ o, P x o then h.choose else {}
  have hg : ∀ x ∈ m.code.zipIdx, P x (g x) := by
    intro x hx
    have h := hP x hx
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  have hfree : ∀ x ∈ m.code.zipIdx, HintFree.list x.1.body = true := fun x hx =>
    hintFree_list _ (hf.code x.1 (mem_of_mem_zipIdx (k := x.2) hx)).2.2
  -- the writer on both outputs
  let md' : Metadata := { md with code := md.code.map dropEntry }
  have hdrop : dropEmptyHints ⟨m, md, ⟨gs, labels⟩⟩ = ⟨m, md', ⟨gs, labels⟩⟩ := by
    have := dropEmptyHints_code ⟨m, md, ⟨gs, labels⟩⟩
    simp only at this
    simp only [dropEmptyHints, md'] at this ⊢
    rw [this]
  have hidx' : (md'.code.any fun x => decide (x.1 ≥ m.code.length)) = false := by
    rw [List.any_map]
    exact hidx
  have e₁ := output_eqH m md gs labels es himp hidx g fun x hx => by
    obtain ⟨b', ha, h₁, -⟩ := hg x hx
    exact ⟨hasHints_false (hfree x hx), b', ha, h₁⟩
  have e₂ := output_eqH m md' gs labels es himp hidx' (filtO ∘ g) fun x hx => by
    obtain ⟨b', ha, -, h₂⟩ := hg x hx
    refine ⟨hasHints_false (hfree x hx), stripEmpty b', ?_, h₂⟩
    rw [cmdOf_dropEntry]
    exact attachHints_filtH (hnd x.2) (hfree x hx) ha
  have heq : Binary.output ⟨m, md', ⟨gs, labels⟩⟩ =
      Binary.output ⟨m, md, ⟨gs, labels⟩⟩ := by
    rw [e₁, e₂, ← List.map_map, writerSectionsH_filtO, writerCodeHints_indexedOf,
      writerCodeHints_indexedOf, LW_filtO _ (cmd := cmdOf md) (fun k => by
        rw [cmdOf_dropEntry]), hintSecs_dropL]
  simp only [hdrop, Binary.outputBytes, Binary.run, heq, hr]
  rfl

/-! ## The normal form -/

theorem norm_code_dropEmptyHints (o : Output) :
    Norm.code (dropEmptyHints o).metadata.code = Norm.code o.metadata.code := by
  rw [dropEmptyHints_code]
  unfold Norm.code
  rw [List.filterMap_map]
  congr 1
  apply List.filterMap_congr
  rintro ⟨k, cm⟩ -
  simp [dropEntry, filtH, List.filter_filter]

theorem norm_metadata_dropEmptyHints (o : Output) :
    Norm.metadata (dropEmptyHints o) = Norm.metadata o := by
  unfold Norm.metadata
  rw [norm_code_dropEmptyHints]
  rfl

/-! ## Module readback with empty hints -/

/-- `decodeModule_outputBytes_code` without the condition that hints are not empty: apply it
to `dropEmptyHints o`, which has the same bytes and the same normal metadata. -/
theorem decodeModule_outputBytes_code' (o : Output) (hf : Fits.module o.payload)
    (hmd : (o.metadata.code.map (·.1)).Nodup)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup)
    (hhint : ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints, Fits.hints x.2)
    (hpri : ∀ e ∈ o.metadata.code, ∀ p, e.2.priority = some p →
      p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32)
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  have hc := dropEmptyHints_code o
  have hmem : ∀ e ∈ (dropEmptyHints o).metadata.code,
      ∃ e₀ ∈ o.metadata.code, e = dropEntry e₀ := by
    intro e he
    rw [hc] at he
    obtain ⟨e₀, h, rfl⟩ := List.mem_map.mp he
    exact ⟨e₀, h, rfl⟩
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := decodeModule_outputBytes_code (dropEmptyHints o) hf
    (by simpa [hc, List.map_map, Function.comp_def, dropEntry] using hmd)
    (fun e he => by
      obtain ⟨e₀, h, rfl⟩ := hmem e he
      exact (hord e₀ h).sublist (List.filter_sublist.map _))
    (fun e he x hx => by
      obtain ⟨e₀, -, rfl⟩ := hmem e he
      simpa [dropEntry, filtH] using (List.mem_filter.mp hx).2)
    (fun e he x hx => by
      obtain ⟨e₀, h, rfl⟩ := hmem e he
      exact hhint e₀ h x (List.mem_filter.mp hx).1)
    (fun e he => by
      obtain ⟨e₀, h, rfl⟩ := hmem e he
      exact hpri e₀ h)
    hpos hcov (outputBytes_dropEmptyHints o hf hord hb)
  exact ⟨d, h₁, h₂, by rw [h₃, norm_metadata_dropEmptyHints], h₄⟩
