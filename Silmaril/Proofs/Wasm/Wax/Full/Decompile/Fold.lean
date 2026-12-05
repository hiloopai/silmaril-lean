module

public import Silmaril.Wasm.Wax.Full.Decompile.Fold.Defs

@[expose] public section

/-! # Proofs: `fold` is inverted by `flatten` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Fold

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile.Fold

theorem withBodies_head (i : Instr) : withBodies (head i) i.bodies = i := by
  cases i <;> rfl

theorem flattenList_append (a b : List Term) :
    flattenList (a ++ b) = flattenList a ++ flattenList b := by
  induction a with
  | nil => simp [flattenList]
  | cons t ts ih => simp [flattenList, ih]

theorem forest_cons (e : Entry) (stk : List Entry) : forest (e :: stk) = forest stk ++ [e.1] := by
  simp [forest]

theorem takeArgs_spec : ∀ (n : Nat) (stk : List Entry),
    forest (takeArgs n stk).2 ++ (takeArgs n stk).1 = forest stk
  | 0, stk => by simp [takeArgs]
  | _ + 1, [] => by simp [takeArgs, forest]
  | n + 1, (t, k) :: stk => by
    unfold takeArgs
    split
    · have ih := takeArgs_spec n stk
      simp only [forest_cons, ← ih, List.append_assoc]
    · simp

theorem takeArgs_length_le : ∀ (n : Nat) (stk : List Entry), (takeArgs n stk).1.length ≤ n
  | 0, stk => by simp [takeArgs]
  | _ + 1, [] => by simp [takeArgs]
  | n + 1, (t, k) :: stk => by
    unfold takeArgs
    split
    · have ih := takeArgs_length_le n stk
      simp only [List.length_append, List.length_singleton]
      omega
    · simp

theorem flatten_push (i : Instr) (a : Arity) (bodies : List (List Term)) (stk : List Entry) :
    flattenList (forest (push i a bodies stk)) =
      flattenList (forest stk) ++ [withBodies (head i) (flattenBodies bodies)] := by
  unfold push
  rw [forest_cons, flattenList_append, ← takeArgs_spec a.ins stk, flattenList_append]
  simp [flattenList, Term.flatten]

theorem flatten_forest_nil : flattenList (forest []) = [] := rfl

variable {σ : Type} (O : Oracle σ)

mutual
theorem flatten_foldSeq (s : σ) (stk : List Entry) : ∀ xs : List Instr,
    flattenList (forest (foldSeq O s stk xs)) = flattenList (forest stk) ++ xs
  | [] => by simp [foldSeq]
  | i :: is => by
    rw [foldSeq, flatten_foldSeq _ _ is, flatten_push, flatten_foldBodies, withBodies_head]
    simp

theorem flatten_foldBodies (s : σ) : ∀ i : Instr, flattenBodies (foldBodies O s i) = i.bodies
  | .block bt b => by
    have h := flatten_foldSeq (O.body s (.block bt b) 0) [] b
    rw [flatten_forest_nil, List.nil_append] at h
    simp only [foldBodies, flattenBodies, Instr.bodies, h]
  | .loop bt b => by
    have h := flatten_foldSeq (O.body s (.loop bt b) 0) [] b
    rw [flatten_forest_nil, List.nil_append] at h
    simp only [foldBodies, flattenBodies, Instr.bodies, h]
  | .tryTable bt cs b => by
    have h := flatten_foldSeq (O.body s (.tryTable bt cs b) 0) [] b
    rw [flatten_forest_nil, List.nil_append] at h
    simp only [foldBodies, flattenBodies, Instr.bodies, h]
  | .if_ bt t e => by
    have h₁ := flatten_foldSeq (O.body s (.if_ bt t e) 0) [] t
    have h₂ := flatten_foldSeq (O.body s (.if_ bt t e) 1) [] e
    rw [flatten_forest_nil, List.nil_append] at h₁ h₂
    simp only [foldBodies, flattenBodies, Instr.bodies, h₁, h₂]
  | .nop | .unreachable | .drop | .select _ | .br _ | .brIf _ | .brTable _ _ | .brOnNull _
  | .brOnNonNull _ | .brOnCast _ _ _ | .brOnCastFail _ _ _ | .call _ | .callRef _
  | .callIndirect _ _ | .return_ | .returnCall _ | .returnCallRef _ | .returnCallIndirect _ _
  | .throw _ | .throwRef | .localGet _ | .localSet _ | .localTee _ | .globalGet _
  | .globalSet _ | .tableGet _ | .tableSet _ | .tableSize _ | .tableGrow _ | .tableFill _
  | .tableCopy _ _ | .tableInit _ _ | .elemDrop _ | .intLoad _ _ _ _ | .floatLoad _ _ _
  | .intStore _ _ _ _ | .floatStore _ _ _ | .vecLoad _ _ _ | .vecLoadLane _ _ _ _
  | .vecStore _ _ | .vecStoreLane _ _ _ _ | .memorySize _ | .memoryGrow _ | .memoryFill _
  | .memoryCopy _ _ | .memoryInit _ _ | .dataDrop _ | .refNull _ | .refIsNull | .refAsNonNull
  | .refEq | .refTest _ | .refCast _ | .refFunc _ | .refI31 | .i31Get _ | .structNew _
  | .structNewDefault _ | .structGet _ _ _ | .structSet _ _ | .arrayNew _ | .arrayNewDefault _
  | .arrayNewFixed _ _ | .arrayNewData _ _ | .arrayNewElem _ _ | .arrayGet _ _ | .arraySet _
  | .arrayLen | .arrayFill _ | .arrayCopy _ _ | .arrayInitData _ _ | .arrayInitElem _ _
  | .externConvertAny | .anyConvertExtern | .intConst _ _ | .floatConst _ _ | .intUnOp _ _
  | .intBinOp _ _ | .intTestOp _ _ | .intRelOp _ _ | .floatUnOp _ _ | .floatBinOp _ _
  | .floatRelOp _ _ | .convert _ | .vecConst _ | .vecUnOp _ | .vecBinOp _ | .vecTernOp _
  | .vecTestOp _ | .vecIntUnOp _ _ | .vecFloatUnOp _ _ | .vecIntBinOp _ _ | .vecFloatBinOp _ _
  | .vecIntTernOp _ _ | .vecFloatTernOp _ _ | .vecAllTrue _ | .vecIntRelOp _ _
  | .vecFloatRelOp _ _ | .vecShiftOp _ _ | .vecBitmask _ | .vecSwizzle _ | .vecShuffle _
  | .vecExtUnOp _ _ _ | .vecExtBinOp _ _ _ | .vecExtTernOp _ _ _ | .vecNarrow _ _ _
  | .vecConvert _ _ _ | .vecSplat _ | .vecExtractLane _ _ _ | .vecReplaceLane _ _ => rfl
end

theorem flatten_fold (s : σ) (e : List Instr) : flattenList (fold O s e) = e := by
  have h := flatten_foldSeq O s [] e
  rwa [flatten_forest_nil, List.nil_append] at h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Fold
