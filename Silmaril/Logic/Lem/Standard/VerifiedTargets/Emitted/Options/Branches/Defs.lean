module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Thms

/-! # Equations of the native operations on Boolean options -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
open Core
open scoped Core

def identityBranch : Branch fragment :=
  ⟨bb, .lam (.app (call .id) (.var 0)), .lam (.var 0)⟩

def caseBranches (isa : Bool) : List (Branch fragment) :=
  let a := Ty.arr .bool (.arr bb .bool)
  [⟨a, .lam (.lam (if isa then lem_app% (call .cases) [.var 1, .var 0, call .absent]
                   else lem_app% (call .first) [call .absent, .var 1, .var 0])),
      .lam (.lam (.var 1))⟩,
   ⟨.arr .bool a,
      .lam (.lam (.lam (if isa then lem_app% (call .cases) [.var 1, .var 0, .app (call .present) (.var 2)]
                        else lem_app% (call .first) [.app (call .present) (.var 2), .var 1, .var 0]))),
      .lam (.lam (.lam (.app (.var 0) (.var 2))))⟩]

def tagBranches : List (Branch fragment) :=
  [⟨.bool, .app (call .isJust) (call .absent), .bool false⟩,
   ⟨bb, .lam (.app (call .isJust) (.app (call .present) (.var 0))), .lam (.bool true)⟩,
   ⟨.bool, .app (call .isNothing) (call .absent), .bool true⟩,
   ⟨bb, .lam (.app (call .isNothing) (.app (call .present) (.var 0))), .lam (.bool false)⟩]

def mapBranches : List (Branch fragment) :=
  [⟨.arr bb opt, .lam (lem_app% (call .map) [.var 0, call .absent]), .lam (call .absent)⟩,
   ⟨.arr .bool (.arr bb opt), .lam (.lam (lem_app% (call .map) [.var 0, .app (call .present) (.var 1)])),
      .lam (.lam (.app (call .present) (.app (.var 0) (.var 1))))⟩]

def bindBranches : List (Branch fragment) :=
  let a := Ty.arr (.arr .bool opt) opt
  [⟨a, .lam (lem_app% (call .bind) [call .absent, .var 0]), .lam (call .absent)⟩,
   ⟨.arr .bool a, .lam (.lam (lem_app% (call .bind) [.app (call .present) (.var 1), .var 0])),
      .lam (.lam (.app (.var 0) (.var 1)))⟩]

/-- Identity is determined by its own equation. -/
def initial := [ref .neg, ref .equiv, ref .eq, ref .absent, ref .present]

def equations (isa : Bool) :=
  identityBranch :: caseBranches isa ++ (if isa then [] else tagBranches) ++ mapBranches ++ bindBranches

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
