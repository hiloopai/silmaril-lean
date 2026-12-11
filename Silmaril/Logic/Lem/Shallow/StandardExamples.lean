module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Proving equations and imported assertions under the standard Lem policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.StandardExamples

def lib := lem_files% ["sequence.lem" =>
"val first : forall 'a. 'a -> list 'a -> 'a
let first d xs = match xs with [] -> d | x :: _ -> x end
assert empty : first true []"]

-- A trailing star permits a spaced operator name. The assertion uses it infix.
def client := lem_files% ["client.lem" =>
"import Sequence
val ( +* ) : bool -> bool -> bool
let ( +* ) x y = Sequence.first false [x; y]
assert nonempty : true +* false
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

-- Exactly the named assertion in the institution pinned to the prepared runtime.
theorem yes_valid : (Development.plain.room d.signature).Entails ∅
    (Development.assertion yes.claim) :=
  (Development.native_iff yes).2.mp yes_proved

theorem no_invalid : ¬(Development.plain.room d.signature).Entails ∅
    (Development.assertion no.claim) :=
  fun h => no_refuted ((Development.native_iff no).2.mpr h)

example : Standard.linkSources .hol _ = .ok base := lib.standard_ok (by decide +kernel)
theorem continues : Development.Continues base.development d.development :=
  Standard.linkAfter_continues (client.resume_ok base (by decide +kernel))

-- Both modules declare `empty`. Reuse the earlier proof at its qualified key.
def oldEmpty := lem_claim% base.development ["Sequence", "empty"]
def importedEmpty := lem_claim% d.development ["Sequence", "empty"]

theorem old_proved : oldEmpty.Holds := by lem_rfl
theorem imported_proved : importedEmpty.Holds :=
  (continues.native_iff oldEmpty importedEmpty).mp old_proved

example : (Standard.linkFiles .hol client.val).isOk = false := by decide +kernel

-- Missing coverage for the empty list is rejected.
def partialFile := lem_files% ["sequence.lem" =>
"val first : list bool -> bool
let first xs = match xs with x :: _ -> x end"]

example : (Standard.linkFiles .hol partialFile.val).isOk = false := by decide +kernel

-- A new carrier in a later batch must be allocated before starting the prefix.
def later := lem_files% ["flags.lem" =>
"import Sequence
type flag = | On | Off
let selected = Sequence.first Off [On]
assert ready : Sequence.first false [true]"]

def prepared := lem_prepare% .isabelle (lib.val ++ later.val)
def initial := lem_start% lib prepared.val
def continued := lem_resume% initial later

example : Standard.prepare .isabelle (lib.val ++ later.val) = .ok prepared.val :=
  prepared.property
example : prepared.val.start _ = .ok initial := lib.start_ok prepared.val (by decide +kernel)
example : (continued.development.world.lookup ["Flags", "selected"]).isSome := by decide +kernel
example : (lem_claim% continued.development ["Flags", "ready"]).Holds := by lem_rfl

def narrow := lem_standard% lib .isabelle
example : (Elaboration.linkAfter narrow.prepared.hooks narrow.development later.val).isOk =
    false := by decide +kernel

namespace Maybe

/-- Lines 15–17 and 83–87 of `library/maybe.lem` at `rems-project/lem`
revision `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`, including trailing spaces. -/
def files := lem_files% ["maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a

val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with\x20
  | Just a -> f a
  | Nothing -> d
end
"]

def plan := lem_prepare% .hol files.val
example : (⟨["Maybe"], "maybe", 1, 0⟩ : Core.TypeCtor) ∈ plan.val.groups.ledger.heads :=
  by decide +kernel

open Core Library.Structural
open Library.Structural.Maybe.Source (Input nominal params)

def linked := lem_standard% files .hol

theorem linked_ok : Standard.linkSources .hol _ = .ok linked :=
  files.standard_ok (by decide +kernel)

example : (Standard.linkFiles .isabelle files.val).isOk = true := by lem_rfl

def ref := lem_export% linked.development ["Maybe", "maybe"]
  ⟨2, .arr (.param 1) (.arr (.arr (.param 0) (.param 1)) (.arr (nominal 1) (.param 1)))⟩

/-- Use the allocator's own list of prior heads. Compare the field
layouts extensionally without hard-coding the standard catalogue. -/
def family := linked.prepared.groups.families[0]'(by decide +kernel)
def prior := family.schema.header.old
theorem header_eq : family.schema.header = Maybe.header prior := by lem_rfl

def checked : Source.Checked linked.prepared.groups (Maybe.header prior) (Maybe.group prior) :=
  ⟨family, by lem_rfl, by lem_rfl, header_eq, Source.shape_injective (by lem_rfl)⟩

section
variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor}
  (c : Source.Checked P (Maybe.header old) (Maybe.group old)) (δ : TyEnv 2)

private def hit (i : Fin 2) (x : Input P.types (k := 1) δ) : Bool :=
  if Source.test (c.original c.law) c.eq Source.sizes (params P.types (k := 1) δ) 0 i x
  then true else false

private def payload (x : Input P.types (k := 1) δ) : (δ 0).carrier :=
  Source.project (c.original c.law) c.eq Source.sizes (params P.types (k := 1) δ) 0
    (1 : Fin 2) x (0 : Fin 1)

private def rows (b : (δ 1).carrier) (f : (δ 0).carrier → (δ 1).carrier)
    (x : Input P.types (k := 1) δ) :=
  if hit c δ 1 x then f (payload c δ x) else if hit c δ 0 x then b else f (payload c δ x)

def nothing : Input P.types (k := 1) δ :=
  c.law.make Source.sizes (params P.types (k := 1) δ) 0 (0 : Fin 2) (fun i : Fin 0 => i.elim0)

def just (x : (δ 0).carrier) : Input P.types (k := 1) δ :=
  c.law.make Source.sizes (params P.types (k := 1) δ) 0 (1 : Fin 2) (fun _ => x)

private theorem rows_nothing b f : rows c δ b f (nothing c δ) = b := by
  unfold rows hit nothing
  erw [Source.test_eq, Source.test_eq, c.law.test_make, c.law.test_make]
  rfl

private theorem rows_just b f x : rows c δ b f (just c δ x) = f x := by
  unfold rows hit payload just
  erw [Source.test_eq, c.law.test_make, Source.project_eq, c.law.select_make]
  rfl

end

attribute [local irreducible] linked checked

private theorem code (δ : TyEnv 2) b f x : ref.apply δ b f x = rows checked δ b f x := by lem_rfl

theorem maybe_nothing (δ : TyEnv 2) b f : ref.apply δ b f (nothing checked δ) = b :=
  (code δ b f _).trans (rows_nothing checked δ b f)

theorem maybe_just (δ : TyEnv 2) b f x : ref.apply δ b f (just checked δ x) = f x :=
  (code δ b f _).trans (rows_just checked δ b f x)

end Maybe

namespace Claims

def files := lem_files% ["test.lem" => "let keep b x = b
module Laws = struct
theorem always : forall x. keep true x
assert never : keep false ([] : list 'a)
end"]
def build := lem_standard% files .hol
def always := lem_goal% build.development ["Test", "Laws", "always"]
def never := lem_goal% build.development ["Test", "Laws", "never"]

example : (build.development.claim? ["Test", "Laws", "never"]).isSome = false := by lem_rfl
example : (build.development.obligation? ["Test", "always"]).isSome = false := by lem_rfl

theorem holds : always.Holds := by
  lem_show ∀ (δ : Core.TyEnv 1) (_ : Fin 1 → (δ 0).carrier), true = true
  exact fun _ _ => rfl

theorem refutes : ¬never.Holds := by
  lem_show ¬ ∀ (δ : Core.TyEnv 1) (_ : @Core.Env 1 0 build.development.world.types δ Fin.elim0), false = true
  intro h
  have e := h (fun _ => ⟨Bool, false⟩) (fun i => i.elim0)
  exact Bool.noConfusion e

end Claims

end Silmaril.Logic.Lem.Shallow.StandardExamples
