module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Targets
public import Silmaril.Logic.Lem.Library.Boolean.Defs

/-! # Two expansions of the Boolean operations in pinned Lem output -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean

open Core Library.Boolean
open Directives.Inline (Templates)
open scoped Core

def name (isa : Bool) (o : Op) : Elaboration.Key :=
  match o with
  | .neg => if isa then ["HOL", "Not"] else ["bool", "~"]
  | .bin .conj => if isa then ["HOL", "conj"] else ["bool", "/\\"]
  | .bin .disj => if isa then ["HOL", "disj"] else ["bool", "\\/"]
  | .bin .imp => if isa then ["HOL", "implies"] else ["min", "==>"]
  | .bin .equiv => if isa then ["HOL", "eq"] else ["min", "="]
  | .bin .xor => []

def ref (o : Op) : Ref fragment 0 := ⟨_, .op o, Fin.elim0⟩
def op : {s : Scheme} → Sym s → Op
  | _, .op o => o

def symbolEq : fragment.SymbolEq := fun _ x y =>
  if h : op x = op y then some ⟨by
    have e : ∀ {s t} (v : Sym s) (w : Sym t), op v = op w → HEq v w := by
      rintro _ _ ⟨o⟩ ⟨p⟩ eq; cases eq; rfl
    exact eq_of_heq (e _ _ h)⟩ else none

/-- There is no native xor constant in these readbacks. -/
def table (isa : Bool) : ImportsTable fragment :=
  ⟨fun r => name isa (op r.sym), (ops.filter (· != .bin .xor)).map ref⟩

def choose {d} {Γ : Ctx 0 d} (p x y : Term Data.fragment Γ .bool) : Term Data.fragment Γ .bool :=
  lem_app% (Data.cond .bool) [p, x, y]

/-- The decision trees produced by Standard's pattern lowering. -/
def body : (o : Op) → Term Data.fragment Fin.elim0 o.ty
  | .neg => .lam (choose (.var 0) (.bool false) (.bool true))
  | .bin b => .lam (.lam (match b with
    | .conj => choose (.var 1) (.var 0) (.bool false)
    | .disj => choose (.var 1) (.bool true) (.var 0)
    | .imp => choose (.var 1) (.var 0) (.bool true)
    | .equiv => choose (.var 1) (.var 0) (choose (.var 0) (.bool false) (.bool true))
    | .xor => choose (.var 1) (choose (.var 0) (.bool false) (.bool true)) (choose (.var 0) (.bool true) (.bool false))))

def source (w : Elaboration.World) : Templates fragment w.frag 0
  | ⟨_, .op .neg, _⟩ => (body .neg).map w.data
  | ⟨_, .op (.bin b), _⟩ => (body (.bin b)).map w.data

def native : Templates fragment fragment 0
  | ⟨_, .op (.bin .xor), _⟩ =>
    .lam (.lam (.app (.global (ref .neg)) (lem_app% (.global (ref (.bin .equiv))) [.var 1, .var 0])))
  | r => .global r

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean
