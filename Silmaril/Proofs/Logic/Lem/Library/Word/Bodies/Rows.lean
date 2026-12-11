module

public import Silmaril.Logic.Lem.Library.Word.Bodies.View
public import Silmaril.Logic.Lem.Library.Word.Bodies.Compiled
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Core Compiled
open scoped Shallow
set_option maxRecDepth 60000

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (x : Den base seq) (bs : List Bool)

def invertRow :=
  let r := readFields s x
  make s r.1 (!r.2.1) (Dependencies.map s t Bool.not r.2.2)

theorem invert_code : bitSeqNot s t x =
    if hit s x then invertRow s t x else invertRow s t x := by lem_rfl

def trimRow (sign : Bool) (low : List Bool) : List Bool :=
  Dependencies.reverse s t (Dependencies.dropWhile s t (sign == ·) (Dependencies.reverse s t low))

def cleanRow :=
  let r := readFields s x
  let a := make s r.1 r.2.1 (trimRow s t r.2.1 r.2.2)
  let n : Nat := get s .nat r.1
  let b := make s r.1 r.2.1 (trimRow s t r.2.1 (Dependencies.take s t (n-1) r.2.2))
  if test s .nat 0 r.1 then a else if test s .nat 1 r.1 then b else a

theorem clean_code : cleanBitSeq s t x =
    if hit s x then cleanRow s t x else cleanRow s t x := by lem_rfl

def shiftRow (n : Nat) :=
  let r := readFields s (cleanBitSeq s t x)
  cleanBitSeq s t (make s r.1 r.2.1 (Dependencies.drop s t n r.2.2))

theorem shift_code (n : Nat) : bitSeqArithmeticShiftRight s t x n =
    if hit s (cleanBitSeq s t x) then shiftRow s t x n else shiftRow s t x n := by lem_rfl

theorem dest_nil : Dependencies.dest_init s t [] = nothing s parts := by lem_rfl

theorem dest_cons (b : Bool) : Dependencies.dest_init s t (b :: bs) =
    just s parts (Dependencies.dest_init_aux s t [] b bs) := by lem_rfl

def fromRow :=
  let r := Dependencies.dest_init s t bs
  let v := get s parts r
  let y := just s seq (make s (just s .nat (Dependencies.length s t bs)) v.2 v.1)
  if test s parts 0 r then nothing s seq else if test s parts 1 r then y else nothing s seq

theorem from_code : bitSeqFromBoolList s t bs = fromRow s t bs := by lem_rfl


abbrev Width (base : TypeModel) := Den base (opt .nat)

def shorten (u v : Width base) : Width base :=
  let n : Nat := get s .nat u
  let m : Nat := get s .nat v
  let no := nothing s .nat
  let yes := just s .nat n
  if (if test s .nat 0 u then true else false) then no
  else if (if test s .nat 1 u then test s .nat 0 v else false) then yes
  else if (if test s .nat 1 u then test s .nat 1 v else false) then
    (if decide (n < m) then yes else no)
  else no

def resizeTail (u v : Width base) (b : Bool) (l : List Bool) (n : Nat) :=
  let old := make s v b l
  let z := Dependencies.dest_init s t (Dependencies.take s t n (Dependencies.append s t l [b]))
  let y := get s parts z
  if test s parts 0 z then old
  else if test s parts 1 z then cleanBitSeq s t (make s u y.2 y.1) else old

def resizeRow (u : Width base) :=
  let r := readFields s (cleanBitSeq s t x)
  let v := shorten s u r.1
  let widen := make s u r.2.1 r.2.2
  if test s .nat 0 v then widen
  else if test s .nat 1 v then resizeTail s t u r.1 r.2.1 r.2.2 (get s .nat v)
  else widen

theorem resize_code (u : Width base) : resizeBitSeq s t u x =
    if hit s (cleanBitSeq s t x) then resizeRow s t x u else resizeRow s t x u := by lem_rfl
end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
