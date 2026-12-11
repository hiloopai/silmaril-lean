module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Loop
public import Silmaril.Logic.Lem.Library.Word.Bodies.Text
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Pulling the list operations from their compiled boolean instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Dependencies
open Core Elaboration Shallow

set_option maxRecDepth 60000

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

def v := (start s t false).booleanLists.constructors

def reverseAppendLoop : Loop (v s t) (bits.arr (bits.arr bits)) :=
  ⟨(binding? Text.reverseAppend "reverseAppend").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def reverseAppendBody := (reverseAppendLoop s t).term

def reverseAppend : List Bool → List Bool → List Bool :=
  (v s t).eval (reverseAppendBody s t)

def withReverseAppend := (v s t).publish ["List","reverseAppend"] (reverseAppendBody s t)

@[inline] def reverseBody :=
  (success ((withReverseAppend s t).check ((binding? Text.reverse "reverse").get (by lem_rfl))
    (bits.arr bits)) (by lem_rfl)).val

def reverse : List Bool → List Bool :=
  (withReverseAppend s t).eval (reverseBody s t)

def withReverse := (withReverseAppend s t).publish ["List","reverse"] (reverseBody s t)

def appendLoop : Loop (withReverse s t) (bits.arr (bits.arr bits)) :=
  ⟨(binding? Text.append "++").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def appendBody := (appendLoop s t).term

def append : List Bool → List Bool → List Bool :=
  (withReverse s t).eval (appendBody s t)

def withAppend := (withReverse s t).publish ["List","++"] (appendBody s t)

def lengthLoop : Loop (withAppend s t) (bits.arr .nat) :=
  ⟨(binding? Text.length "length").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def lengthBody := (lengthLoop s t).term

def length : List Bool → Nat :=
  (withAppend s t).eval (lengthBody s t)

def withLength := (withAppend s t).publish ["List","length"] (lengthBody s t)

def map_trLoop : Loop (withLength s t) (bits.arr (pred.arr (bits.arr bits))) :=
  ⟨(binding? Text.map_tr "map_tr").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def map_trBody := (map_trLoop s t).term

def map_tr : List Bool → (Bool → Bool) → List Bool → List Bool :=
  (withLength s t).eval (map_trBody s t)

def withMap_tr := (withLength s t).publish ["List","map_tr"] (map_trBody s t)

def count_mapLoop : Loop (withMap_tr s t) (pred.arr (bits.arr (.arr .nat bits))) :=
  ⟨(binding? Text.count_map "count_map").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def count_mapBody := (count_mapLoop s t).term

def count_map : (Bool → Bool) → List Bool → Nat → List Bool :=
  (withMap_tr s t).eval (count_mapBody s t)

def withCount_map := (withMap_tr s t).publish ["List","count_map"] (count_mapBody s t)

@[inline] def mapBody :=
  (success ((withCount_map s t).check ((binding? Text.map "map").get (by lem_rfl))
    (pred.arr (bits.arr bits))) (by lem_rfl)).val

def map : (Bool → Bool) → List Bool → List Bool :=
  (withCount_map s t).eval (mapBody s t)

def withMap := (withCount_map s t).publish ["List","map"] (mapBody s t)

@[inline] def reverseMapBody :=
  (success ((withMap s t).check ((binding? Text.reverseMap "reverseMap").get (by lem_rfl))
    (pred.arr (bits.arr bits))) (by lem_rfl)).val

def reverseMap : (Bool → Bool) → List Bool → List Bool :=
  (withMap s t).eval (reverseMapBody s t)

def withReverseMap := (withMap s t).publish ["List","reverseMap"] (reverseMapBody s t)

def splitAtAccLoop : Loop (withReverseMap s t) (bits.arr (.arr .nat (bits.arr (bits.prod bits)))) :=
  ⟨(binding? Text.splitAtAcc "splitAtAcc").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def splitAtAccBody := (splitAtAccLoop s t).term

def splitAtAcc : List Bool → Nat → List Bool → List Bool × List Bool :=
  (withReverseMap s t).eval (splitAtAccBody s t)

def withSplitAtAcc := (withReverseMap s t).publish ["List","splitAtAcc"] (splitAtAccBody s t)

@[inline] def splitAtBody :=
  (success ((withSplitAtAcc s t).check ((binding? Text.splitAt "splitAt").get (by lem_rfl))
    (Ty.arr .nat (bits.arr (bits.prod bits)))) (by lem_rfl)).val

def splitAt : Nat → List Bool → List Bool × List Bool :=
  (withSplitAtAcc s t).eval (splitAtBody s t)

def withSplitAt := (withSplitAtAcc s t).publish ["List","splitAt"] (splitAtBody s t)

@[inline] def takeBody :=
  (success ((withSplitAt s t).check ((binding? Text.take "take").get (by lem_rfl))
    (Ty.arr .nat (bits.arr bits))) (by lem_rfl)).val

def take : Nat → List Bool → List Bool :=
  (withSplitAt s t).eval (takeBody s t)

def withTake := (withSplitAt s t).publish ["List","take"] (takeBody s t)

@[inline] def dropBody :=
  (success ((withTake s t).check ((binding? Text.drop "drop").get (by lem_rfl))
    (Ty.arr .nat (bits.arr bits))) (by lem_rfl)).val

def drop : Nat → List Bool → List Bool :=
  (withTake s t).eval (dropBody s t)

def withDrop := (withTake s t).publish ["List","drop"] (dropBody s t)

def splitWhile_trLoop : Loop (withDrop s t) (pred.arr (bits.arr (bits.arr (bits.prod bits)))) :=
  ⟨(binding? Text.splitWhile_tr "splitWhile_tr").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def splitWhile_trBody := (splitWhile_trLoop s t).term

def splitWhile_tr : (Bool → Bool) → List Bool → List Bool → List Bool × List Bool :=
  (withDrop s t).eval (splitWhile_trBody s t)

def withSplitWhile_tr := (withDrop s t).publish ["List","splitWhile_tr"] (splitWhile_trBody s t)

@[inline] def splitWhileBody :=
  (success ((withSplitWhile_tr s t).check ((binding? Text.splitWhile "splitWhile").get (by lem_rfl))
    (pred.arr (bits.arr (bits.prod bits)))) (by lem_rfl)).val

def splitWhile : (Bool → Bool) → List Bool → List Bool × List Bool :=
  (withSplitWhile_tr s t).eval (splitWhileBody s t)

def withSplitWhile := (withSplitWhile_tr s t).publish ["List","splitWhile"] (splitWhileBody s t)

@[inline] def dropWhileBody :=
  (success ((withSplitWhile s t).check ((binding? Text.dropWhile "dropWhile").get (by lem_rfl))
    (pred.arr (bits.arr bits))) (by lem_rfl)).val

def dropWhile : (Bool → Bool) → List Bool → List Bool :=
  (withSplitWhile s t).eval (dropWhileBody s t)

def withDropWhile := (withSplitWhile s t).publish ["List","dropWhile"] (dropWhileBody s t)

def dest_init_auxLoop : Loop (withDropWhile s t) (bits.arr (.arr .bool (bits.arr parts))) :=
  ⟨(binding? Text.dest_init_aux "dest_init_aux").get (by lem_rfl), false, by lem_rfl, by lem_rfl⟩

@[inline] def dest_init_auxBody := (dest_init_auxLoop s t).term

def dest_init_aux : List Bool → Bool → List Bool → List Bool × Bool :=
  (withDropWhile s t).eval (dest_init_auxBody s t)

def withDest_init_aux := (withDropWhile s t).publish ["List","dest_init_aux"] (dest_init_auxBody s t)

@[inline] def dest_initBody :=
  (success ((withDest_init_aux s t).check ((binding? Text.dest_init "dest_init").get (by lem_rfl))
    (bits.arr (opt parts))) (by lem_rfl)).val

def dest_init := (withDest_init_aux s t).eval (dest_initBody s t)

def withDest_init := (withDest_init_aux s t).publish ["List","dest_init"] (dest_initBody s t)

end Silmaril.Logic.Lem.Library.Word.Bodies.Dependencies
