module

public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Complete Lem classes2 client with reduced numerical imports

Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, tests/backends/classes2.lem
and library/num.lem 33–35, 52–54, 233–241, 292–300. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
open scoped Shallow
set_option maxRecDepth 25000

def inputs := lem_files% [
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumAdd 'a )\x20
  val (+) [`numAdd`] : 'a -> 'a -> 'a
end
val natFromNumeral : numeral -> nat
declare hol      target_rep function natFromNumeral x = (``x : nat)
declare ocaml    target_rep function natFromNumeral = `Nat_big_num.to_int`
declare isabelle target_rep function natFromNumeral n = (``n : nat)
declare coq      target_rep function natFromNumeral = ``

instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val natAdd : nat -> nat -> nat
declare hol      target_rep function natAdd = infix `+`
declare ocaml    target_rep function natAdd = infix `+`
declare isabelle target_rep function natAdd = infix `+`
declare coq      target_rep function natAdd = `Coq.Init.Peano.plus`

instance (NumAdd nat)
  let (+) = natAdd
end
",
  "pervasives_extra.lem" => "include import Num",
  "classes2.lem" => "open import Pervasives_extra

class ( Count 'a )\x20
  val to_num : 'a -> nat
end


instance (Count nat)
  let to_num x = x
end


instance (Count bool)
  let to_num x = if x then 0 else 1
end


type bintree 'a =\x20
 | Leaf of 'a
 | Node of bintree 'a * bintree 'a

let rec to_num_bintree (t : bintree 'a) = match t with
   Leaf v -> to_num v
 | Node t1 t2 -> to_num_bintree t1 + to_num_bintree t2
end

instance forall 'a. Count 'a => (Count (bintree 'a))
  let to_num = to_num_bintree
end


type my_pair = My_pair of (nat * bintree bool * bool)
let to_num_my_pair (My_pair (n, t, b)) = to_num n + to_num t + to_num b

instance (Count my_pair)
  let to_num = to_num_my_pair
end

type my_pair2 = My_pair2 of (nat * bintree bool * bool)

instance (Count my_pair2)
  let to_num x = match x with
    | My_pair2 (n, t, b) -> to_num n + to_num t + to_num b
  end
end

"]

/-- Local observations, linked after the original root. -/
def client := "open import Num Classes2
val bs : bintree bool
let bs = Node (Leaf true) (Node (Leaf false) (Leaf false))
val ns : bintree nat
let ns = Node (Node (Leaf 2) (Leaf 5)) (Leaf 8)
let direct_b = to_num_bintree bs
let direct_n = to_num_bintree ns
let via_b = to_num bs
let via_n = to_num ns
let pair_a = to_num (My_pair (7, bs, false))
let pair_b = to_num (My_pair2 (7, bs, true))"

def observe {r D fs} (b : Elaboration.DevelopmentWith r D fs) : Elaboration.Check (List Nat) := do
  let _ := b.world.types
  ["direct_b", "direct_n", "via_b", "via_n", "pair_a", "pair_b"].mapM fun n => do
    let x ← b.exported ⟨⟨default, "Client"⟩, [⟨default, n⟩]⟩ .nat
    return x.term.value b.world.runtime Fin.elim0

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
