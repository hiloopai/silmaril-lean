module

@[expose] public section

namespace Silmaril.Formats.Tar.Wire

structure PaxRecord where
  digits : List UInt8
  keyword : List UInt8
  value : List UInt8
  deriving DecidableEq

def PaxRecord.bytes (r : PaxRecord) : List UInt8 :=
  r.digits ++ [32] ++ r.keyword ++ [61] ++ r.value ++ [10]

def PaxRecord.decimal (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def PaxRecord.readMany? (limit : Nat) (input : List UInt8) : Option (List PaxRecord) :=
  match input with
  | [] => some []
  | b :: tail => do
    let digits := (b :: tail).takeWhile PaxRecord.decimal
    guard (!digits.isEmpty)
    let n := digits.foldl (fun n c => min (limit + 1) (10 * n + (c.toNat - 48))) 0
    guard (digits.length + 4 ≤ n && n ≤ limit)
    let body := ((b :: tail).take n).drop digits.length
    guard (body.length + digits.length == n && body.head? == some 32 && body.getLast? == some 10)
    let pair := body.tail.dropLast
    let keyword := pair.takeWhile (· != 61)
    guard (!keyword.isEmpty && keyword.all fun c => c != 0 && c != 10)
    let 61 :: value := pair.drop keyword.length | none
    let rest ← PaxRecord.readMany? (limit - n) (tail.drop (n - 1))
    return ⟨digits, keyword, value⟩ :: rest
termination_by input.length

def pax? (payload : List UInt8) : Option (List PaxRecord) :=
  PaxRecord.readMany? payload.length payload

end Silmaril.Formats.Tar.Wire
