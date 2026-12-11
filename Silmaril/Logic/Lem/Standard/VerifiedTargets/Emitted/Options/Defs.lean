module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Maybe.Imports
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Comparator
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Datatype
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims

/-! # Kernel identities used by the Boolean instances of Maybe -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core

namespace Options
open scoped Core

abbrev opt := optionType .bool
abbrev bb : Ty 0 := .arr .bool .bool

/-- Ground operation identities, including two alternative argument orders
and the source-only inequality abbreviation. Expressions use ordinary Core. -/
inductive Op where
  | neg | id | equiv | eq | ne | absent | present | isJust | isNothing | cases | first | map | bind
  deriving DecidableEq, Repr

def Op.ty : Op → Ty 0
  | .neg | .id => bb
  | .equiv => .arr .bool bb
  | .eq | .ne => .arr opt (.arr opt .bool)
  | .absent => opt
  | .present => .arr .bool opt
  | .isJust | .isNothing => .arr opt .bool
  | .cases => .arr .bool (.arr bb (.arr opt .bool))
  | .first => .arr opt (.arr .bool (.arr bb .bool))
  | .map => .arr bb (.arr opt opt)
  | .bind => .arr opt (.arr (.arr .bool opt) opt)

abbrev fragment := Ground.fragment Op.ty
abbrev ref := Ground.ref Op.ty

def name (isa : Bool) : Op → Elaboration.Key
  | .neg => Boolean.name isa .neg
  | .id => if isa then ["Fun", "id"] else ["combin", "I"]
  | .equiv | .eq => Boolean.name isa (.bin .equiv)
  | .absent => if isa then ["Option", "option.None"] else ["option", "NONE"]
  | .present => if isa then ["Option", "option.Some"] else ["option", "SOME"]
  | .map => if isa then ["Option", "option.map_option"] else ["option", "OPTION_MAP"]
  | .bind => if isa then ["Option", "bind"] else ["option", "OPTION_BIND"]
  | .isJust => ["option", "IS_SOME"]
  | .isNothing => ["option", "IS_NONE"]
  | .first => ["option", "option_CASE"]
  | .cases => ["Option", "option.case_option"]
  | .ne => []

def table (isa : Bool) : ImportsTable fragment :=
  let shared : List Op := [.neg, .id, .equiv, .eq, .absent, .present, .map, .bind]
  ⟨fun r => name isa (Ground.op r.sym),
    (shared ++ (if isa then [.cases] else [.first, .isJust, .isNothing] : List Op)).map ref⟩

def call {d} {Γ : Ctx 0 d} (o : Op) : Term fragment Γ (ref o).type := .global (ref o)

def native (isa : Bool) : Directives.Inline.Templates fragment fragment 0
  | ⟨_, .op .ne, _⟩ => .lam (.lam (.app (call .neg) (lem_app% (call .eq) [.var 1, .var 0])))
  | ⟨_, .op .isJust, _⟩ =>
    if isa then .lam (.app (call .neg) (lem_app% (call .eq) [.var 0, call .absent])) else call .isJust
  | ⟨_, .op .isNothing, _⟩ => if isa then .lam (lem_app% (call .eq) [.var 0, call .absent]) else call .isNothing
  | ⟨_, .op .cases, _⟩ => if isa then call .cases else .lam (.lam (.lam (lem_app% (call .first) [.var 0, .var 2, .var 1])))
  | r => .global r

/-- Interpret each typed operation via ordinary options, independently of
the terms installed by the source linker. -/
def model {D : TypeModel} (e : @Val _ D Fin.elim0 opt ≃ Option Bool) : Model fragment
  | _, .op .neg, _ => Bool.not
  | _, .op .id, _ => id
  | _, .op .equiv, _ => fun (x y : Bool) => x == y
  | _, .op .eq, _ => fun x y => e x == e y
  | _, .op .ne, _ => fun x y => !(e x == e y)
  | _, .op .absent, _ => e.symm none
  | _, .op .present, _ => fun x => e.symm (some x)
  | _, .op .isJust, _ => fun x => (e x).isSome
  | _, .op .isNothing, _ => fun x => (e x).isNone
  | _, .op .cases, _ => fun d f x => (e x).elim d f
  | _, .op .first, _ => fun x d f => (e x).elim d f
  | _, .op .map, _ => fun f x => e.symm ((e x).map f)
  | _, .op .bind, _ => fun x f => e.symm ((e x).bind (e ∘ f))

end Options
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
