module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Proving equations and imported assertions under the standard Lem policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.StandardExamples

def lib := lem_files% ["sequence.lem" =>
"val first : forall 'a. 'a -> list 'a -> 'a
let first d xs = match xs with [] -> d | x :: _ -> x end"]

def client := lem_files% ["client.lem" =>
"import Sequence
assert nonempty : Sequence.first false [true; false]
assert empty : Sequence.first false []"]

def base := lem_standard% lib .hol
def d := lem_resume% base client

def ref := lem_export% d.development ["Sequence", "first"]
  ⟨1, .arr (.param 0) (.arr (.list (.param 0)) (.param 0))⟩

def first (A : HOL.Pointed) : A.carrier → List A.carrier → A.carrier := lem_at% ref [A]

theorem first_nil (A : HOL.Pointed) (x : A.carrier) : first A x [] = x := by lem_rfl

theorem first_cons (A : HOL.Pointed) (x y : A.carrier) (ys : List A.carrier) :
    first A x (y :: ys) = y := by lem_rfl

theorem first_eq_headD (A : HOL.Pointed) (x : A.carrier) (xs : List A.carrier) :
    first A x xs = xs.headD x := by
  cases xs <;> simp only [first_nil, first_cons, List.headD]

def yes := lem_claim% d.development ["Client", "nonempty"]
def no := lem_claim% d.development ["Client", "empty"]

theorem yes_eq : yes.claim.run = first ⟨Bool, false⟩ false [true, false] := by lem_rfl
theorem yes_proved : yes.Holds := by rw [NamedClaim.Holds, yes_eq, first_cons]
theorem no_eq : no.claim.run = first ⟨Bool, false⟩ false [] := by lem_rfl
theorem no_refuted : ¬no.Holds := by rw [NamedClaim.Holds, no_eq, first_nil]; decide

example : Standard.linkSources .hol _ = .ok base := lib.standard_ok (by decide +kernel)
example : Standard.linkAfter base _ = .ok d := client.resume_ok base (by decide +kernel)
example : (Standard.linkFiles .hol client.val).isOk = false := by decide +kernel

-- Missing coverage for the empty list is rejected.
def partialFile := lem_files% ["sequence.lem" =>
"val first : list bool -> bool
let first xs = match xs with x :: _ -> x end"]

example : (Standard.linkFiles .hol partialFile.val).isOk = false := by decide +kernel

-- Prepare both batches together before checking the first one.
def prepared := lem_prepare% .isabelle (lib.val ++ client.val)
def initial := lem_start% lib prepared.val
def continued := lem_resume% initial client

example : Standard.prepare .isabelle (lib.val ++ client.val) = .ok prepared.val :=
  prepared.property
example : Elaboration.linkSourcesWith prepared.val.rules prepared.val.types prepared.val.hooks _ =
    .ok initial.source := lib.start_ok prepared.val (by decide +kernel)
example : (lem_claim% continued.development ["Client", "nonempty"]).Holds := by lem_rfl

end Silmaril.Logic.Lem.Shallow.StandardExamples
