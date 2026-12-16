module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms

/-! Store-to-load forwarding for one nominal cell. Eliminate only a
reload of the very same cell through the same SSA operand. -/

@[expose] public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions

open Silmaril.SSA.SimpleProfiles (Allowed Grants Heap)
open Silmaril.SSA.SimpleProfiles.Nominal (Schema Cell Objects runMemory forward_cell)
open Silmaril.SSA.SQLite.CallsABI.Nominal (View)
open Arith (Env Var Width)

variable {s : Schema} {Γ : List Width} (c : Cell s)
variable (p : Var Γ i64) (x : Var Γ (width c.value.val.erase))

def reload : Body (s.opaque .mem) Γ [width c.value.val.erase] :=
  .effect (.write c) (.cons p (.cons x .nil))
    (.effect (.read c) (.cons p .nil) (.yield (.cons .here .nil)))

def forwarded : Body (s.opaque .mem) Γ [width c.value.val.erase] :=
  .effect (.write c) (.cons p (.cons x .nil)) (.yield (.cons x .nil))

theorem forwarded_ok {predicates : Bool} {v : View} {ts out : Scope}
    (ok : bodyOK predicates v ts out (reload c p x)) :
    bodyOK predicates v ts out (forwarded c p x) := by
  simp [reload, forwarded, bodyOK, Selects, Locals.indices, prototype, atoms, Var.index] at ok ⊢
  exact ⟨ok.1, (congrArg (fun t => [t]) ok.1.1.2).trans ok.2.2⟩

theorem forwarded_memory (env : Env Γ) (os : Objects) (g : Grants) (h : Heap)
    (rd : Allowed g.reads c.value.val.erase (env.get p) c.off) :
    runMemory os g ((reload c p x).eval env) h = runMemory os g ((forwarded c p x).eval env) h :=
  forward_cell os g h c (env.get p) (env.get x)
    (fun v => .done (Env.cons (w := width c.value.val.erase) v .nil)) rd

/-- Check the read grant at this input. The validated replacement
keeps the store, its live-object check and its write grant. -/
def forwardCell? (env : Env Γ) (g : Grants) :
    Option { b : Body (s.opaque .mem) Γ [width c.value.val.erase] //
      (∀ v predicates ts out, bodyOK predicates v ts out (reload c p x) → bodyOK predicates v ts out b) ∧
      (∀ os h, runMemory os g ((reload c p x).eval env) h = runMemory os g (b.eval env) h) } :=
  let addr : BitVec 64 := env.get p
  if rd : Allowed g.reads c.value.val.erase addr c.off then
    some ⟨forwarded c p x, fun _ _ _ _ ok => forwarded_ok c p x ok,
      fun os h => forwarded_memory c p x env os g h rd⟩
  else none

end Silmaril.MLIR.SQLite.Nominal.Functions
