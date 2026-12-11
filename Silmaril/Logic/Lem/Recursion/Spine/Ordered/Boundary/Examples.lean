module

public import Silmaril.Logic.Lem.Recursion.Examples.Catalogue
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Init.Data.Repr

/-! # Guarded and two-list recursions from Word

List (593–599) and Word (31–37, 122–130) at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
Only the numeric imports use local aliases.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000

def files := lem_files% [
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLessEqual : nat -> nat -> bool
val natLess : nat -> nat -> bool
let (=) x y = if natLess x y then false else natLessEqual x y
val natMinus : nat -> nat -> nat
let (-) = natMinus",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val replicate : forall 'a. nat -> 'a -> list 'a
let rec replicate n x =
  match n with
    | 0 -> []
    | n' + 1 -> x :: replicate n' x
  end
declare termination_argument replicate = automatic",
  "word.lem" => "open import Num List
let rec boolListFrombitSeqAux n s bl =
  if n = 0 then [] else
  match bl with
    | []       -> replicate n s
    | b :: bl' -> b :: (boolListFrombitSeqAux (n-1) s bl')
  end
declare termination_argument boolListFrombitSeqAux = automatic

val bitSeqBinopAux : (bool -> bool -> bool) -> bool -> list bool -> bool -> list bool -> list bool
let rec bitSeqBinopAux binop s1 bl1 s2 bl2 =
  match (bl1, bl2) with
    | ([], []) -> []
    | (b1 :: bl1', []) -> (binop b1 s2) :: bitSeqBinopAux binop s1 bl1' s2 []
    | ([], b2 :: bl2') -> (binop s1 b2) :: bitSeqBinopAux binop s1 []   s2 bl2'
    | (b1 :: bl1', b2 :: bl2') -> (binop b1 b2) :: bitSeqBinopAux binop s1 bl1' s2 bl2'
  end
declare termination_argument bitSeqBinopAux = automatic"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def project (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)

theorem linked_ok (isa : Bool) : Standard.linkSources (target isa) _ = .ok (project isa) := files.standard_ok _

abbrev padTy : Ty 1 := .arr .nat (.arr (.param 0) (.arr (.list (.param 0)) (.list (.param 0))))
abbrev bits : Ty 0 := .list .bool
abbrev opTy : Ty 0 := .arr .bool (.arr .bool .bool)
abbrev bothTy := opTy.arr (.arr .bool (bits.arr (.arr .bool (bits.arr bits))))

def padSymbol (isa : Bool) := (Shallow.value? (project isa).development ["Word","boolListFrombitSeqAux"]
  ⟨1, padTy⟩).get (by cases isa <;> lem_rfl)

def bothSymbol (isa : Bool) := (Shallow.value? (project isa).development ["Word","bitSeqBinopAux"]
  ⟨0, bothTy⟩).get (by cases isa <;> lem_rfl)

/-- Replay on fixed scalar carriers to reduce the imported numeric
operations under the kernel. Both projects use the same input. -/
noncomputable def flat (isa : Bool) :=
  let c : Library.Numbers.Catalogue (Library.Scalar.types .unit) := ⟨target isa, [], []⟩
  files.link (Recursion.Examples.Catalogue.policy c) _ (Recursion.Examples.Catalogue.hooks c)
    (by cases isa <;> lem_rfl)

noncomputable def pad (isa : Bool) (δ : TyEnv 1) : Nat → (δ 0).carrier → List (δ 0).carrier → List (δ 0).carrier :=
  ((Shallow.value? (flat isa).development ["Word","boolListFrombitSeqAux"] ⟨1, padTy⟩).get
    (by cases isa <;> lem_rfl)).apply δ

abbrev Both := (Bool → Bool → Bool) → Bool → List Bool → Bool → List Bool → List Bool

def both (isa : Bool) : Both := (bothSymbol isa).apply Fin.elim0

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
