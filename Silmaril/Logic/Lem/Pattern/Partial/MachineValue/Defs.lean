module

public import Silmaril.Logic.Lem.Pattern.Partial.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Partial functions on the machine model's value type

Selected declarations of rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
The imports retain the type aliases, optional values and map operations
used by these functions. The import and re-export lists are reduced.
The PPC extracts are copyright 2010, 2011 Institut National de Recherche
en Informatique et en Automatique (INRIA), Susmit Sarkar, Peter Sewell and
Jade Alglave. All rights reserved. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.MachineValue
open Core Elaboration Library.Scalar Library.Numbers.FixedTypes
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
",
  "basic_classes.lem" => "open import Bool
class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
default_instance forall 'a. (Eq 'a)\x20
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality
type ordering = LT | EQ | GT
val defaultCompare   : forall 'a. 'a -> 'a -> ordering
declare hol      target_rep function defaultCompare =\x20
declare isabelle target_rep function defaultCompare =\x20
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. ( SetType 'a )\x20
  let setElemCompare = defaultCompare
end
",
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a
",
  "set.lem" => "open import Basic_classes
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool\x20
",
  "map.lem" => "open import Basic_classes Maybe Set
type map 'k 'v
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. SetType 'a => ( MapKeyType 'a )
  let mapKeyCompare = setElemCompare
 end
val lookup          : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> maybe 'v
val domain : forall 'k 'v. MapKeyType 'k, SetType 'k => map 'k 'v -> set 'k
val member          : forall 'k 'v. MapKeyType 'k, SetType 'k, Eq 'k => 'k -> map 'k 'v -> bool
let inline member k m = k IN domain m
",
  "num.lem" => "type int32\x20\n",
  "pervasives_extra.lem" => "include import Basic_classes Num Maybe Map",
  "machineDefUtils.lem" => "open import Pervasives_extra\n",
  "machineDefFreshIds.lem" => "open import Pervasives_extra\nopen import MachineDefUtils\ntype flexsym = nat\n",
  "bitwiseCompatibility.lem" => "open import Pervasives_extra\ntype word = int32\n",
  "machineDefValue.lem" => "open import Pervasives_extra
open import MachineDefUtils
open import MachineDefFreshIds
open import BitwiseCompatibility

type cst =\x20
  | Concrete of word
  | Symbolic of string
type value =
  | Rigid of cst
  | Flexible of flexsym
let intToV i = Rigid (Concrete i)
let unop op v1 = match v1 with
| Rigid (Concrete i1) -> Rigid (Concrete (op i1))
(* | Rigid (Symbolic s1) -> *)
(*     Warn.user_error \"illegal operation on %s\" s1 *)
(* | Var _ -> raise Undetermined *)
end

let binop op_op op v1 v2 = match (v1,v2) with
| (Rigid (Concrete i1),Rigid (Concrete i2)) -> Rigid (Concrete (op i1 i2))
(* | (Rigid (Concrete _),Rigid (Symbolic _)) *)
(* | (Rigid (Symbolic _),Rigid (Concrete _)) *)
(* | (Rigid (Symbolic _),Rigid (Symbolic _)) -> *)
(*     Warn.user_error *)
(*       \"illegal operation %s on constants %s and %s\" *)
(*       (Op.pp_op op_op) (pp_v v1) (pp_v v2) *)
(* | _,_ -> raise Undetermined *)
end
type solution = Map.map flexsym value

let is_determined v =\x20
  match v with
  | Rigid _ -> true
  | Flexible _ -> false
  end

let subst_var (soln : solution) (v : value) : value =\x20
  match v with
  | Rigid _ -> v
  | Flexible c -> if Map.member c soln\x20
                  then match Map.lookup c soln with\x20
                       | Just x -> x\x20
                       end
                  else v
  end
"]

noncomputable section
variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

/-- No type or body proposals are required for the machine selectors. -/
def plan := (Shallow.success (Standard.prepare t files.val (profile := Standard.mathematical t))
  (by rcases ok with rfl | rfl <;> lem_rfl)).val

def linked := files.link (plan t ok).pointRules (plan t ok).types (plan t ok).pointHooks
  (by rcases ok with rfl | rfl <;> lem_rfl)

def vTy {n} : Ty n := atom ["MachineDefValue"] "value"
def unary : Scheme := ⟨0, .arr (.arr int32 int32) (.arr vTy vTy)⟩
def binary : Scheme := ⟨1, .arr (.param 0) (.arr (.arr int32 (.arr int32 int32)) (.arr vTy (.arr vTy vTy)))⟩

def unRef := (Shallow.value? (linked t ok).development ["MachineDefValue", "unop"] unary).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def binRef := (Shallow.value? (linked t ok).development ["MachineDefValue", "binop"] binary).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def intRef := (Shallow.value? (linked t ok).development ["MachineDefValue", "intToV"] ⟨0, .arr int32 vTy⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

abbrev V := @Val _ (plan t ok).types Fin.elim0 vTy
abbrev W := @Val _ (plan t ok).types Fin.elim0 int32
theorem word_carrier : W t ok = BitVec 32 := by rcases ok with rfl | rfl <;> lem_rfl

def point : V t ok := (@Ty.denote _ (plan t ok).types Fin.elim0 vTy).point

def concrete : W t ok → V t ok := (intRef t ok).apply Fin.elim0
def unop : (W t ok → W t ok) → V t ok → V t ok := (unRef t ok).apply Fin.elim0
def binop (A : HOL.Pointed) : A.carrier → (W t ok → W t ok → W t ok) → V t ok → V t ok → V t ok :=
  (binRef t ok).apply (fun _ => A)

/-- The raw constructor result scheme before monomorphic instantiation. -/
def result := (⟨["MachineDefValue"], ["value"], 0, 0, []⟩ : Datatype.Header).self Datatype.Adapter.anchor 0
def flexRef := (Shallow.value? (linked t ok).development ["MachineDefValue", "Flexible"] ⟨0, .arr .nat result⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def flexible (k : Nat) : V t ok :=
  (flexRef t ok).apply (fun _ => @Ty.denote _ (plan t ok).types Fin.elim0 .bool) k

def detRef := (Shallow.value? (linked t ok).development ["MachineDefValue", "is_determined"] ⟨0, .arr vTy .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)
def isDetermined : V t ok → Bool := (detRef t ok).apply Fin.elim0

def substitute : Scheme := ⟨0, .arr (Library.Collections.mapTy .nat vTy) (.arr vTy vTy)⟩
def subRef := (Shallow.value? (linked t ok).development ["MachineDefValue", "subst_var"] substitute).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

/-- Interpret the solution type using the map carrier of the prepared batch. -/
def observe (g : @Val _ (plan t ok).types Fin.elim0 substitute.body)
    (m : Nat → Option (V t ok)) : V t ok → V t ok :=
  g (cast ((plan t ok).maps.carrier Fin.elim0 .nat vTy).symm m)

def substVar := observe t ok ((subRef t ok).apply Fin.elim0)

end
end Silmaril.Logic.Lem.Pattern.Partial.MachineValue
