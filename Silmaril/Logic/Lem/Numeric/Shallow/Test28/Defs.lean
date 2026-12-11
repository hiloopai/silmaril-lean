module

public import Silmaril.Logic.Lem.Numeric.Shallow.Standard
public import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The independently sized segments of Lem's test28

Source extracts from reMs Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
tests/ident_backend/basic_pats.lem and library/num.lem (NOTICES/Lem/LICENSE).
Of the two Pervasives re-exports keep the path to Num.
-/

public section
namespace Silmaril.Logic.Lem.Numeric.Test28
open scoped Shallow

def imports := lem_files% [
  "num.lem" => "class inline ( Numeral 'a )
  val fromNumeral : numeral -> 'a
end
val natFromNumeral : numeral -> nat
declare hol      target_rep function natFromNumeral x = (``x : nat)
declare isabelle target_rep function natFromNumeral n = (``n : nat)
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end",
  "pervasives.lem" => "include import Num",
  "pervasives_extra.lem" => "include import Pervasives"]

def client := lem_files% [
  "basic_pats.lem" => "open import Pervasives_extra
let test28 [| x y |] = (1:nat)"]

def name : Surface.Path := ⟨⟨default, "Basic_pats"⟩, [⟨default, "test28"⟩]⟩
abbrev arg : Ty 1 2 := .vector (.param 0) (.add (.var 1) (.var 0))
abbrev profile : FamilyProfile := ⟨1, 2, [], .arr arg .nat⟩

private def inputs {ss} (_ : Shallow.Parsed ss) := ss

def sources : Elaboration.Sources := inputs imports ++ inputs client

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

def prior := imports.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

def linked := client.resume (prior ht) (by rcases ht with rfl | rfl <;> lem_rfl)

theorem prior_ok : Standard.linkSources t _ = .ok (prior ht) := imports.standard_ok _

theorem linked_ok : Standard.linkAfter (prior ht) _ = .ok (linked ht) := client.resume_ok _ _

def split := (Shallow.family? (linked ht).development (Elaboration.components name) profile).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

theorem carriers : (linked ht).development.world.types = Vector.types (linked ht).prepared.types :=
  (linked ht).development.files.extension.types_eq.trans (linked ht).prepared.vectors.symm

end Silmaril.Logic.Lem.Numeric.Test28
