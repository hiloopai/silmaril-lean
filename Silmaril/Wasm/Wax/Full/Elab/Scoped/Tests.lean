module

import Silmaril.Wasm.Wax.Full.Elab.Scoped.Thms
meta import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

/-! # Shadowing and the two scopes of a while step -/

namespace Silmaril.Wasm.Wax.Full.Elab.Scoped.Tests

def x : Ident := ⟨"x", ⟨2, 3⟩⟩
def y : Ident := ⟨"y", ⟨8, 9⟩⟩
def label : Label := ⟨"again", ⟨4, 7⟩⟩
def readX : Instr Loc := .mk (.get x) ⟨10, 11⟩ {}
def decl : Instr Loc := .noLoc (.let_ [(some y, some .i32)] none)
def shadow : Instr Loc := .noLoc (.let_ [(some x, some .i32)] (some readX))
def write (z : Ident) : Instr Loc := .noLoc (.set x none (.noLoc (.get z)))

def cycle (l : Option Label) (z : Ident) : Instr Loc :=
  .noLoc (.while_ l readX (some (write z)) (.noLoc [decl]))

def nested : Nat → Instr Loc
  | 0 => .noLoc (.while_ none (.noLoc (.char 'a')) none (.noLoc [.noLoc .nop]))
  | n + 1 => .mk (.while_ (some label) readX (some (write x))
      ⟨[shadow, cycle none y, nested n], ⟨12, 30⟩⟩) ⟨4, 30⟩ { branch := some ⟨true, .dummy⟩ }

private theorem wellScoped (n : Nat) {Γ : List String} (hx : x.desc ∈ Γ) :
    Stmt Γ (nested n) Γ := by
  induction n generalizing Γ with
  | zero => exact .loop .char (.cons .nop .nil)
  | succ n ih =>
    have hx' : x.desc ∈ x.desc :: Γ := .head _
    have inner : Stmt (x.desc :: Γ) (cycle none y) (x.desc :: Γ) :=
      .step (.get hx') (.cons .declare .nil) (.set (.tail _ hx') (.get (.head _)))
    exact .step (.get hx)
      (.cons (.bind (.get hx)) (.cons inner (.cons (ih hx') .nil))) (.set hx (.get hx))

/-- The same variable read in a labelled step would escape its scope. -/
example : ¬ Stmt [x.desc] (cycle (some label) y) [x.desc] := by
  intro bad
  cases bad with
  | step _ _ next =>
    cases next with
    | set _ rhs =>
      cases rhs with
      | get bound => simp [x, y] at bound

/-- Both step scopes, a repeated local name and an explicit function label. -/
example (n : Nat) (env : ModuleEnv) :
    ∃ ts st, Elab.run env (elabFuncWith config [(some x, .i32)] [] [nested n] .dummy
        (some label)) = .ok (ts, st) ∧ Instr.mapInfoList Annot.loc ts = [nested n] := by
  obtain ⟨ts, st, run, _, erase, _⟩ := elabFuncWith_body [] false env [(some x, .i32)]
    (by simp) (.cons (wellScoped n (by simp [names])) .nil) .dummy (some label)
  exact ⟨ts, st, run, erase⟩

-- With empty module tables there is no global fallback for the escaped read.
#guard match Elab.run {} (elabFuncWith config [(some x, .i32)] []
    [cycle (some label) y] .dummy) with
  | .error d => d.loc == y.loc && d.message == "unbound variable `y`"
  | .ok _ => false

end Silmaril.Wasm.Wax.Full.Elab.Scoped.Tests
