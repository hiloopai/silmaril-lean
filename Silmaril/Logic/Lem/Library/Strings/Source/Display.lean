module

public import Silmaril.Logic.Lem.Library.Strings.Source.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Actual Show string dictionary and typed observations

Excerpts from Lem 3802cb0, library/show.lem. See NOTICES/Lem/LICENSE.
The client fixes the source type at which to resolve the method.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Source
open Core Shallow
open Scalar (string)
set_option maxRecDepth 40000

def shows := lem_files% [
  "show.lem" => "open import String
class (Show 'a)
  val show: 'a -> string
end

instance (Show string)
  let show s = \"\\\"\" ^ s ^ \"\\\"\"
end",
  "use.lem" => "open import String Show
val quote : string -> string
let quote s = show s"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
def classPolicy := (policy t).combine (Classes.Adapter.adapter t D) rfl
def before := files.link _ D (classPolicy t).hooks (by rcases on with rfl | rfl <;> lem_rfl)
def after := shows.after (before t on) (classPolicy t).hooks (by rcases on with rfl | rfl <;> lem_rfl)

def quote := (value? (after t on).development ["Use", "quote"] ⟨0, string.arr string⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

theorem quote_append (s : List UInt8) :
    (quote t on).apply Fin.elim0 s = append t on [34] (append t on s [34]) := by
  rcases on with rfl | rfl <;> lem_rfl

/-- A specification for observing the client, never installed as an external. -/
def quoted : Numbers.Op D := ⟨"Use", "quote", string.arr string, fun (s : List UInt8) => 34 :: (s ++ [34])⟩

theorem quote_eq (s : List UInt8) :
    (quote t on).apply Fin.elim0 s = 34 :: (s ++ [34]) := by
  rw [quote_append, append_eq, append_eq]; rfl

theorem quote_key : (quote t on).key = quoted.key := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem realize {r : Elaboration.Rules} {fs bPath} {b : Elaboration.DevelopmentWith r D fs}
    (e : Numbers.Op D) (u : Value b bPath e.scheme) (k : u.key = e.key)
    (h : u.apply Fin.elim0 = e.value) : e.Realized b.world.frame := by
  refine ⟨b.files.extension.types_eq, u.symbol, k ▸ u.found, ?_⟩
  intro δ; cases show δ = Fin.elim0 from funext fun i => i.elim0; exact h

/-- Use Numbers.Op.hol4_iff or isabelle_iff for any typed observation
of this particular, source-defined value. -/
theorem quote_realized : quoted.Realized (after t on).development.world.frame :=
  realize quoted (quote t on) (quote_key t on) (funext (quote_eq t on))

/-- The alternate spelling resolves to the original operator. -/
def strcat : Numbers.Op D :=
  ⟨"String", "^", string.arr (string.arr string), fun (s r : List UInt8) => s ++ r⟩

theorem append_key : (appendRef t on).key = strcat.key := by
  rcases on with rfl | rfl <;> lem_rfl

theorem append_realized : strcat.Realized (dev t on).development.world.frame :=
  realize strcat (appendRef t on) (append_key t on) (funext fun x => funext (append_eq t on x))

end Silmaril.Logic.Lem.Library.Strings.Source
