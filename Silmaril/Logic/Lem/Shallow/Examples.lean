module

public import Silmaril.Logic.Lem.Shallow.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Import the Lem composition operator and reason with native equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Examples
open Elaboration

/-- Verbatim declarations from `library/function.lem`, lines 38–39, at
`rems-project/lem` revision `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`. -/
def library := lem_files% ["function.lem" =>
"val comb : forall 'a 'b 'c. ('b -> 'c) -> ('a -> 'b) -> ('a -> 'c)
let comb f g = (fun x -> f (g x))"]

def client := lem_files% ["client.lem" =>
"import Function
module F = Function
let neg b = if b then false else true
assert yes : F.comb neg neg true
assert no : F.comb neg neg false"]

def imports := lem_link% library
def project := lem_after% imports client {}

def combScheme : Core.Scheme :=
  let a := Core.Ty.param (0 : Fin 3)
  let b := Core.Ty.param (1 : Fin 3)
  let c := Core.Ty.param (2 : Fin 3)
  ⟨3, .arr (.arr b c) (.arr (.arr a b) (.arr a c))⟩

def combRef := lem_export% project.development ["Client", "F", "comb"] combScheme
def negRef := lem_export% project.development ["Client", "neg"] ⟨0, .arr .bool .bool⟩

def comb (A B C : HOL.Pointed) :
    (B.carrier → C.carrier) → (A.carrier → B.carrier) → A.carrier → C.carrier :=
  lem_at% combRef [A, B, C]

def neg : Bool → Bool := lem_at% negRef []

theorem comb_eq (A B C : HOL.Pointed) (f : B.carrier → C.carrier)
    (g : A.carrier → B.carrier) (x : A.carrier) :
    comb A B C f g x = f (g x) := by lem_rfl

theorem neg_eq (x : Bool) : neg x = (if x then false else true) := by lem_rfl

def yes := lem_claim% project.development ["Client", "yes"]
def no := lem_claim% project.development ["Client", "no"]

abbrev bit : HOL.Pointed := ⟨Bool, false⟩

theorem yes_eq : yes.claim.run = comb bit bit bit neg neg true := by lem_rfl
theorem no_eq : no.claim.run = comb bit bit bit neg neg false := by lem_rfl

/-- Reason directly by rewriting the equations of the imported functions. -/
theorem yes_holds : yes.Holds := by
  rw [NamedClaim.Holds, yes_eq, comb_eq, neg_eq, neg_eq]
  rfl

/-- Successful checking also accepts this false assertion. -/
theorem no_false : ¬no.Holds := by
  rw [NamedClaim.Holds, no_eq, comb_eq, neg_eq, neg_eq]
  decide

/-- Alternatively, reuse an independently written native function and proof. -/
def complement : Bool → Bool
  | false => true
  | true => false

theorem complement_twice (x : Bool) : complement (complement x) = x := by cases x <;> rfl

theorem neg_complement : neg = complement := by
  funext x
  rw [neg_eq]
  cases x <;> rfl

example : yes.Holds := by
  rw [NamedClaim.Holds, yes_eq, comb_eq, neg_complement]
  exact complement_twice true

example : @Core.Term.value _ yes.claim.origin.types _ _ yes.claim.origin.runtime
    yes.claim.checked.term Fin.elim0 = true := yes.holds_iff.mp yes_holds

example : combRef.key = ["Function", "comb"] := by lem_rfl
example : yes.claim.kind = .assertion := by lem_rfl
example : inferredNames 2 = ["#0", "#1"] := by lem_rfl

example : linkSourcesWith _ _ {} _ = .ok imports :=
  library.link_ok (by decide +kernel)

example : linkAfter {} imports.development client.val = .ok project.development :=
  client.after_ok imports (by decide +kernel)

example (n : Nat) : comb ⟨Nat, 0⟩ bit ⟨List Bool, []⟩
    (fun b => [b]) (· == 0) n = [n == 0] := by rw [comb_eq]

-- Public aliases, canonical claim labels and path components are distinct.
example : (value? project.development ["Client", "F.comb"] combScheme).isSome = false := by
  decide +kernel
example : (value? project.development ["Client", "F", "comb"] ⟨0, .bool⟩).isSome = false := by
  decide +kernel
example : (project.development.claim? ["Function", "yes"]).isSome = false := by decide +kernel
example : (linkFilesWith {target := .hol} Core.TypeModel.unit {} client.val).isOk = false := by
  decide +kernel

-- Batched inputs can arrive in reverse dependency order. Inactive claims
-- are absent and the explicit policy can reject an otherwise legal claim.
def batch := lem_files% [
  "b.lem" => "import A assert {hol} p : A.x",
  "dir/a.lem" => "(* keep this comment *) let x = true"]

def closed := lem_basic% batch .hol
example : linkSources .hol _ = .ok closed := batch.basic_ok (by decide +kernel)
example : (lem_claim% closed.development ["B", "p"]).Holds := by lem_rfl

def ocaml := lem_link% batch with {target := .ocaml} Core.TypeModel.unit {}
example : (ocaml.development.claim? ["B", "p"]).isSome = false := by decide +kernel

def refuseNames : Hooks (some {target := .hol}) Core.TypeModel.unit where
  expression _ _ _ _ _ _ _ _ e _ :=
    if e.val matches .ident _ then some (reject e.span "unexpected name") else none

example : (linkFilesWith _ _ refuseNames batch.val).isOk = false := by decide +kernel

end Silmaril.Logic.Lem.Shallow.Examples
