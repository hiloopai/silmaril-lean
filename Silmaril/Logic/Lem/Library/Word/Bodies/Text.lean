module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Literal library bindings at Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd

See NOTICES/Lem/LICENSE. Each binding is parsed by the ordinary frontend. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Text
open Core Elaboration Shallow

set_option maxRecDepth 60000

def reverseAppend := lem_files% ["list.lem" =>
"let rec reverseAppend l1 l2 = match l1 with\x20
                                | [] -> l2
                                | x :: xs -> reverseAppend xs (x :: l2)
                               end"]

def reverse := lem_files% ["list.lem" =>
"let reverse l = reverseAppend l []\x20"]

def append := lem_files% ["list.lem" =>
"let rec (++) xs ys = match xs with
                     | [] -> ys
                     | x :: xs' -> x :: (xs' ++ ys)
                   end"]

def length := lem_files% ["list.lem" =>
"let rec length l =
  match l with
    | [] -> 0
    | x :: xs -> length xs + 1
  end"]

def map_tr := lem_files% ["list.lem" =>
"let rec map_tr rev_acc f l = match l with
  | [] -> reverse rev_acc
  | x :: xs -> map_tr ((f x) :: rev_acc) f xs
end"]

def count_map := lem_files% ["list.lem" =>
"let rec count_map f l ctr =\x20\x20
  match l with\x20\x20
  | []       -> []\x20\x20
  | hd :: tl -> f hd ::\x20
    (if ctr < 5000 then count_map f tl (ctr + 1)\x20
    else map_tr [] f tl)
  end"]

def map := lem_files% ["list.lem" =>
"let map f l = count_map f l 0\x20"]

def reverseMap := lem_files% ["list.lem" =>
"let inline reverseMap f l = reverse (map f l)"]

def splitAtAcc := lem_files% ["list.lem" =>
"let rec splitAtAcc revAcc n l =\x20
  match l with
    | []    -> (reverse revAcc, [])
    | x::xs -> if n <= 0 then (reverse revAcc, l) else splitAtAcc (x::revAcc) (n-1) xs
  end"]

def splitAt := lem_files% ["list.lem" =>
"let rec splitAt n l =\x20
   splitAtAcc [] n l"]

def take := lem_files% ["list.lem" =>
"let take n l = fst (splitAt n l)"]

def drop := lem_files% ["list.lem" =>
"let drop n l = snd (splitAt n l)"]

def splitWhile_tr := lem_files% ["list.lem" =>
"let rec splitWhile_tr p xs acc = match xs with
  | []    ->
    (reverse acc, [])
  | x::xs ->
    if p x then
      splitWhile_tr p xs (x::acc)
    else
      (reverse acc, x::xs)
end"]

def splitWhile := lem_files% ["list.lem" =>
"let splitWhile p xs = splitWhile_tr p xs []"]

def dropWhile := lem_files% ["list.lem" =>
"let dropWhile p l = snd (splitWhile p l)"]

def dest_init_aux := lem_files% ["list.lem" =>
"let rec dest_init_aux rev_init last_elem_seen to_process =
  match to_process with
    | []    -> (reverse rev_init, last_elem_seen)
    | x::xs -> dest_init_aux (last_elem_seen::rev_init) x xs
  end"]

def dest_init := lem_files% ["list.lem" =>
"let dest_init l = match l with
  | [] -> Nothing
  | x::xs -> Just (dest_init_aux [] x xs)
end"]

def bitSeqNot := lem_files% ["word.lem" =>
"val bitSeqNot : bitSequence -> bitSequence
let bitSeqNot (BitSeq len s bl) = BitSeq len (not s) (List.map not bl)"]

def cleanBitSeq := lem_files% ["word.lem" =>
"val cleanBitSeq : bitSequence -> bitSequence
let cleanBitSeq (BitSeq len s bl) = match len with
  | Nothing -> (BitSeq len s (List.reverse (dropWhile (isEqual s) (List.reverse bl))))
  | Just n  -> (BitSeq len s (List.reverse (dropWhile (isEqual s) (List.reverse (List.take (n-1) bl)))))
end"]

def bitSeqArithmeticShiftRight := lem_files% ["word.lem" =>
"val bitSeqArithmeticShiftRight : bitSequence -> nat -> bitSequence
let bitSeqArithmeticShiftRight bs n =\x20
  let (BitSeq len s bl) = cleanBitSeq bs in
  cleanBitSeq (BitSeq len s (drop n bl))"]

def bitSeqFromBoolList := lem_files% ["word.lem" =>
"val bitSeqFromBoolList : list bool -> maybe bitSequence
let bitSeqFromBoolList bl =
  match dest_init bl with
    | Nothing -> Nothing
    | Just (bl', s) -> Just (BitSeq (Just (List.length bl)) s bl')
  end"]

def resizeBitSeq := lem_files% ["word.lem" =>
"val resizeBitSeq : maybe nat -> bitSequence -> bitSequence
let resizeBitSeq new_len bs =
  let (BitSeq len s bl) = cleanBitSeq bs in
  let shorten_opt = match (new_len, len) with
     | (Nothing, _) -> Nothing
     | (Just l1, Nothing) -> Just l1
     | (Just l1, Just l2) -> if (l1 < l2) then Just l1 else Nothing
  end in
  match shorten_opt with
    | Nothing -> BitSeq new_len s bl
    | Just l1 -> (
        let bl' = List.take l1 (bl ++ [s]) in
        match dest_init bl' with
          | Nothing -> (BitSeq len s bl) (* do nothing if size 0 is requested *)
          | Just (bl'', s') -> cleanBitSeq (BitSeq new_len s' bl'')
	end)
  end"]

def integerFromBoolListAux := lem_files% ["word.lem" =>
"let rec integerFromBoolListAux (acc : integer) (bl : list bool) =\x20
  match bl with\x20
    | [] -> acc
    | (true :: bl') -> integerFromBoolListAux ((acc * 2) + 1) bl'
    | (false :: bl') -> integerFromBoolListAux (acc * 2) bl'
  end"]

def integerFromBoolList := lem_files% ["word.lem" =>
"let integerFromBoolList (sign, bl) =\x20
   if sign then\x20
     ~(integerFromBoolListAux 0 (List.reverseMap not bl) + 1)
   else integerFromBoolListAux 0 (List.reverse bl)"]

def integerFromBitSeq := lem_files% ["word.lem" =>
"val integerFromBitSeq : bitSequence -> integer
let integerFromBitSeq bs =
  let (BitSeq len s bl) = cleanBitSeq bs in
  integerFromBoolList (s, bl)"]

def integerSignature := lem_files% ["word.lem" =>
"val integerFromBoolList : (bool * list bool) -> integer"]

def writeSignature := lem_files% ["word.lem" =>
"val boolListFromInteger :    integer -> bool * list bool"]

def boolListFromNatural := lem_files% ["word.lem" =>
"let rec boolListFromNatural acc (remainder : natural) =
 if (remainder > 0) then\x20
   (boolListFromNatural (((remainder mod 2) = 1) :: acc)\x20
      (remainder / 2))
 else
   List.reverse acc\x20"]

def boolListFromInteger := lem_files% ["word.lem" =>
"let boolListFromInteger (i : integer) =\x20
  if (i < 0) then
    (true, List.map not (boolListFromNatural [] (naturalFromInteger (~(i + 1)))))
  else
    (false, boolListFromNatural [] (naturalFromInteger i))"]

def bitSeqFromInteger := lem_files% ["word.lem" =>
"val bitSeqFromInteger : maybe nat -> integer -> bitSequence
let bitSeqFromInteger len_opt i =
  let (s, bl) = boolListFromInteger i in
  resizeBitSeq len_opt (BitSeq Nothing s bl)"]

def replicate := lem_files% ["list.lem" =>
"val replicate : forall 'a. nat -> 'a -> list 'a
let rec replicate n x =
  match n with
    | 0 -> []
    | n' + 1 -> x :: replicate n' x
  end"]

def padSignature := lem_files% ["word.lem" =>
"val boolListFrombitSeq : nat -> bitSequence -> list bool"]

def boolListFrombitSeqAux := lem_files% ["word.lem" =>
"let rec boolListFrombitSeqAux n s bl =
  if n = 0 then [] else
  match bl with
    | []       -> replicate n s
    | b :: bl' -> b :: (boolListFrombitSeqAux (n-1) s bl')
  end"]

def boolListFrombitSeq := lem_files% ["word.lem" =>
"let boolListFrombitSeq n (BitSeq _ s bl) = boolListFrombitSeqAux n s bl"]

def bitSeqShiftLeft := lem_files% ["word.lem" =>
"val bitSeqShiftLeft : bitSequence -> nat -> bitSequence
let bitSeqShiftLeft (BitSeq len s bl) n = cleanBitSeq (BitSeq len s (replicate n false ++ bl))"]

def bitSeqLogicalShiftRight := lem_files% ["word.lem" =>
"val bitSeqLogicalShiftRight : bitSequence -> nat -> bitSequence
let bitSeqLogicalShiftRight bs n =\x20
  if (n = 0) then cleanBitSeq bs else
  let (BitSeq len s bl) = cleanBitSeq bs in
  match len with
    | Nothing -> cleanBitSeq (BitSeq len s (drop n bl))
    | Just l -> cleanBitSeq (BitSeq len false ((drop n bl) ++ replicate l s))
  end"]

def naturalNumerals := lem_files% ["num.lem" =>
"instance (Numeral natural)
  let fromNumeral n = naturalFromNumeral n
end"]

def maxByLessEqual := lem_files% ["basic_classes.lem" =>
"val maxByLessEqual : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> 'a
let ~{isabelle} maxByLessEqual le x y = if (le y x) then x else y
let inline {isabelle} maxByLessEqual le x y = if (le y x) then x else y"]

def defaultMax := lem_files% ["basic_classes.lem" =>
"val defaultMax : forall 'a. Ord 'a => 'a -> 'a -> 'a
let inline defaultMax = maxByLessEqual (<=)"]

def natMax := lem_files% ["num.lem" =>
"val natMax : nat -> nat -> nat
let inline natMax = defaultMax"]

def bitSeqArithUnaryOp := lem_files% ["word.lem" =>
"val bitSeqArithUnaryOp : (integer -> integer) -> bitSequence -> bitSequence
let bitSeqArithUnaryOp uop bs =
  let (BitSeq len _ _) = bs in
  bitSeqFromInteger len (uop (integerFromBitSeq bs))"]

def bitSeqArithBinOp := lem_files% ["word.lem" =>
"val bitSeqArithBinOp : (integer -> integer -> integer) -> bitSequence -> bitSequence -> bitSequence
let bitSeqArithBinOp binop bs1 bs2 =
  let (BitSeq len1 _ _) = bs1 in
  let (BitSeq len2 _ _) = bs2 in
  let len = match (len1, len2) with\x20
    | (Just l1, Just l2) -> Just (max l1 l2)
    | _ -> Nothing
  end in
  bitSeqFromInteger len (binop (integerFromBitSeq bs1) (integerFromBitSeq bs2))"]

def original {ss : Sources} (_ : Parsed ss) := ss

def excerpts := [original reverseAppend,
  original reverse,
  original append,
  original length,
  original map_tr,
  original count_map,
  original map,
  original reverseMap,
  original splitAtAcc,
  original splitAt,
  original take,
  original drop,
  original splitWhile_tr,
  original splitWhile,
  original dropWhile,
  original dest_init_aux,
  original dest_init,
  original bitSeqNot,
  original cleanBitSeq,
  original bitSeqArithmeticShiftRight,
  original bitSeqFromBoolList,
  original resizeBitSeq,
  original integerFromBoolListAux,
  original integerFromBoolList,
  original integerFromBitSeq,
  original integerSignature,
  original writeSignature,
  original boolListFromNatural,
  original boolListFromInteger,
  original bitSeqFromInteger,
  original replicate,
  original padSignature,
  original boolListFrombitSeqAux,
  original boolListFrombitSeq,
  original bitSeqShiftLeft,
  original bitSeqLogicalShiftRight,
  original maxByLessEqual,
  original defaultMax,
  original natMax,
  original bitSeqArithUnaryOp,
  original bitSeqArithBinOp,
  original naturalNumerals].flatten

end Silmaril.Logic.Lem.Library.Word.Bodies.Text
