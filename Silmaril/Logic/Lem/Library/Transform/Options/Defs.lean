module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Defs
import all Silmaril.Logic.Lem.Directives.Linker.Declaration
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Parsed option aliases in Transform under the standard policy

Excerpts from Lem 3802cb0, library/{maybe,transform}.lem. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Transform.Options
open Core Shallow Elaboration
set_option maxRecDepth 40000

/-- Only the import facade is synthetic. The declaration and type bodies
are the two pinned source ranges. -/
def files := lem_files% [
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
  "pervasives_extra.lem" => "include import Maybe",
  "transform.lem" => "include import Pervasives_extra

type option 'a = maybe 'a
declare lem target_rep type option = `maybe`\x20

let lem_transform None = Nothing
let lem_transform Some = Just

declare pattern_match exhaustive maybe 'a = [ None; Some ; ]\x20\x20
"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
def linked := files.standard t (by rcases on with rfl | rfl <;> lem_rfl)
theorem linked_ok : Standard.linkSources t _ = .ok (linked t on) :=
  files.standard_ok (by rcases on with rfl | rfl <;> lem_rfl)

abbrev nullary : Scheme := ⟨1, Ty.named Structural.Maybe.head Datatype.Adapter.anchor Ty.param⟩
abbrev unary : Scheme := ⟨1, .arr (.param 0) (Ty.named Structural.Maybe.head Datatype.Adapter.anchor Ty.param)⟩

/-- The singleton substitution produced when generalizing the unannotated alias. -/
def σ : Fin 1 → Ty 1 := unaryArgs fun i => Inference.Pattern.quantify [0] (0 + i.val)
abbrev inst (s : Ty 1) : Scheme := ⟨1, s.subst σ⟩

def noneRef := (value? (linked t on).development ["Transform", "None"] (inst nullary.body)).get
  (by rcases on with rfl | rfl <;> lem_rfl)
def someRef := (value? (linked t on).development ["Transform", "Some"] (inst unary.body)).get
  (by rcases on with rfl | rfl <;> lem_rfl)
def nothing := (value? (linked t on).development ["Maybe", "Nothing"] nullary).get
  (by rcases on with rfl | rfl <;> lem_rfl)
def just := (value? (linked t on).development ["Maybe", "Just"] unary).get
  (by rcases on with rfl | rfl <;> lem_rfl)

theorem param_eq : σ = Ty.param := by
  funext i; cases Fin.eq_zero i; rfl

theorem body_eq (a : Ty 1) : a.subst σ = a := by rw [param_eq, Ty.subst_id]

def transport {target reg w fs path a b} {d : Build target reg w fs}
    (u : Value d path ⟨1, a⟩) (h : a = b) : Value d path ⟨1, b⟩ := h ▸ u

def noneValue := transport (noneRef t on) (body_eq nullary.body)
def someValue := transport (someRef t on) (body_eq unary.body)

end Silmaril.Logic.Lem.Library.Transform.Options
