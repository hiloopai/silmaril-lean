module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Body
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Reading a linked polymorphic definition with two equal dictionary types -/

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow
open Core Reconstruction.Expression
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Examples
set_option maxRecDepth 60000

def input := lem_files% [
  "base.lem" => "class (C 'a) val first : 'a -> bool end
class (D 'a) val second : 'a -> bool end
instance (C bool) let first x = x end
instance (D bool) let second x = false end
val pick : forall 'a. D 'a, C 'a => 'a -> bool
let pick x = if first x then second x else true",
  "client.lem" => "open import Base
let result = pick true"]

def project (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

def rhs (k : Elaboration.Key) : Elaboration.Job → Option (Elaboration.Namespace × Surface.Expr)
  | .definition l ns _ e => if k = l then some (ns, e) else none
  | .install s d _ => do
    let (x, e) ← Adapter.binding d.val
    guard (s.key x.val = k)
    return (s.visible, e)
  | _ => none

private def inspect (isa : Bool) : Elaboration.Check Bool := do
  let p := project isa
  let b := p.development
  let w := b.world
  let k := ["Client","result"]
  let some (ns, e) := b.files.jobs.findSome? (rhs k) | Elaboration.reject default "no RHS"
  let notes := p.prepared.classes.readNotes (w := w) b.files.extension.rules_eq
  let c := (Adapter.inventory notes ns).context
  let some body := w.bodyAt k | Elaboration.reject default "no body"
  if eq : body.scheme = (⟨0,.bool⟩ : Scheme) then
    let t : Term w.frag Fin.elim0 (.bool : Ty 0) := cast (congrArg (Elaboration.Body w.frag) eq) body.term
    let some r := Read.read w ns code ready (proposer w c ns (ps := [])).step 12 [] Fin.elim0 e.val t
      | Elaboration.reject default "no reconstruction"
    let _ := w.types
    return r.tree.denote w.runtime Fin.elim0 (meaning (ctx := c) (ns := ns) (ps := []) w.runtime Fin.elim0) (fun i => i.elim0)
  else Elaboration.reject default "wrong type"

example (isa : Bool) : (inspect isa).toOption = some false := by cases isa <;> lem_rfl

def plain := (Ty.param (0 : Fin 1)).arr .bool
def c₁ : Class := ⟨["Base","C"], [("first",plain)], false⟩
def c₂ : Class := ⟨["Base","D"], [("second",plain)], false⟩
def sig : Qualified := ⟨⟨1,plain⟩,[⟨c₂,0⟩,⟨c₁,0⟩]⟩
def key := ["Base","pick"]
abbrev w (isa : Bool) := (project isa).development.world
def src (isa : Bool) := ((project isa).development.files.jobs.findSome? (rhs key)).get
  (by cases isa <;> lem_rfl)
def ctx (isa : Bool) :=
  let p := project isa
  let notes := p.prepared.classes.readNotes (w := w isa) p.development.files.extension.rules_eq
  (Adapter.inventory notes (src isa).1).context

theorem spec (isa : Bool) : (ctx isa).qualified.lookup key = some sig := by cases isa <;> lem_rfl

def saved (isa : Bool) := ((w isa).bodyAt key).get (by cases isa <;> lem_rfl)
theorem ty (isa : Bool) : (saved isa).scheme = sig.lower := by cases isa <;> lem_rfl
def closed (isa : Bool) := cast (congrArg (Elaboration.Body (w isa).frag) (ty isa)) (saved isa).term

def opened (isa : Bool) := (openArgs? (a := plain) (sig.domains Ty.param) (closed isa)).get
  (by cases isa <;> lem_rfl)

def localNames := Adapter.slots sig

def tree? (isa : Bool) :=
  Read.read (w isa) (src isa).1 code ready (proposer (w isa) (ctx isa) (src isa).1 (ps := ["a"])).step
    12 localNames sig.ctx (src isa).2.val (opened isa).val

def tree (isa : Bool) := (tree? isa).get (by cases isa <;> lem_rfl)

/-- Reversing the two dictionary slots preserves every Core type.
It changes the method projection, so the reader must reject it. -/
theorem swapped (isa : Bool) :
    (Read.read (w isa) (src isa).1 code ready (proposer (w isa) (ctx isa) (src isa).1 (ps := ["a"])).step
      12 localNames.reverse sig.ctx (src isa).2.val (opened isa).val).isNone := by
  cases isa <;> lem_rfl

theorem licensed_body (isa : Bool) :
    Elaboration.Lowers (w isa) (src isa).1 ["a"] localNames sig.ctx (src isa).2.val plain (opened isa).val.erase :=
  (tree isa).lowers (licensed (project isa).prepared.classes (project isa).development.files.extension.rules_eq rfl)

/-- No hypothesis about the values of either dictionary. -/
theorem interprets (isa : Bool) {T : TypeModel} (M : @Model T (w isa).frag)
    (hd : M.reduct (w isa).data = Data.model) (hl : M.reduct (w isa).lists = Lists.model)
    (δ : TyEnv 1) (xs : Env δ (sig.domains Ty.param)) :
    Curried.uncurry δ (sig.domains Ty.param) plain ((closed isa).value M δ) xs =
      (tree isa).tree.denote (ps := ["a"]) M δ (meaning (ps := ["a"]) M δ)
        (Indreln.Binders.extend (fun i => i.elim0) xs) :=
  (eval_open _ _ (opened isa) M δ _ xs).trans
    (congrFun ((tree isa).eval hd hl (realizes (ps := ["a"]) M δ hd)) _)

end Silmaril.Logic.Lem.Classes.Reconstruction.Examples
