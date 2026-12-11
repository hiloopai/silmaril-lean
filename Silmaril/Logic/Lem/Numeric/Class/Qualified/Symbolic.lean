module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Arguments

/-! # Length class constraints inside symbolic expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Elaboration (World Namespace Check reject)
open Source (Signature Locals)
variable {s : Signature} {F : Core.Fragment} {w : World} {notes : List Note}
  {ns : Namespace} {p : Surface.Path}

def locals (ls : Locals s) : List (Need s) → Locals s
  | [] => ls
  | a :: ds => locals (a.slot :: ls) ds

def abstract (ls : Locals s) (b : s.params.Ty) :
    (ds : List (Need s)) → Expr F s.scheme.ranges (Source.ctx (locals ls ds)) b →
    Expr F s.scheme.ranges (Source.ctx ls) (arrows ds b)
  | [], t => t
  | a :: ds, t => .lam (abstract (a.slot :: ls) b ds t)

/-- The first declared constraint is the outermost lambda. Looking
from the outside prevents a user binder from impersonating a slot. -/
def binding (ds : List (Need s)) (ls : Locals s) (ν : Assignment s.params.sizes.length) : Bound ls.length :=
  fun path width j => ∃ i : Fin ds.length, (ds.get i).path = path ∧ ν (ds.get i).index = width ∧
    ds.length ≤ ls.length ∧ j.val + i.val + 1 = ls.length ∧ ls.get j = (ds.get i).slot

abbrev Head (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path) (s : Signature) :=
  Use w notes ns p s.params.types.length s.scheme.ranges

variable (ds : List (Need s)) (ls : Locals s) (u : Head w notes ns p s)

abbrev Inputs := ∀ ν, Satisfies s.scheme.ranges ν → u.Args ν (Source.ctx ls ν) (binding ds ls ν)

def expr (xs : Inputs ds ls u) : Expr w.frag s.scheme.ranges (Source.ctx ls) u.result :=
  .leaf fun ν ok => u.term ν ok (xs ν ok)

def prepare (sample : Assignment s.params.sizes.length) (i : u.Index) :
    Check (∀ ν, Satisfies s.scheme.ranges ν → Argument w notes (Source.ctx ls ν)
      (binding ds ls ν) (u.need i).path ((u.width i).eval ν) (u.domains ν i)) := do
  for r in List.finRange ds.length do
    let a := ds.get r
    if h : a.path = (u.need i).path ∧ Solver.proves s.scheme.ranges (.eq (.var a.index) (u.width i)) then
      let v := ls.length - (r.val + 1)
      if ok : v < ls.length ∧ ds.length ≤ ls.length ∧ v + r.val + 1 = ls.length then
        let j : Fin ls.length := ⟨v, ok.1⟩
        if same : ls.get j = a.slot ∧ Solver.compatible s.scheme.ranges a.dict (u.domain i) then
          return fun ν hv => .localVar j
            ⟨r, h.1, Solver.sound h.2 ν hv, ok.2.1, ok.2.2, same.1⟩
            ((Source.ctx_get ls j ν).trans (by rw [same.1]; exact Solver.compatible_sound same.2 ν hv))
      reject p.root.span "length class binder differs from its declared slot"
  u.factory i sample (Source.ctx ls) (binding ds ls)

inductive Inserted (ds : List (Need s)) (ls : Locals s) (p : Surface.Path) :
    (a : s.params.Ty) → Expr w.frag s.scheme.ranges (Source.ctx ls) a → Prop where
  | mk (u : Head w notes ns p s) (args : Inputs ds ls u) : Inserted ds ls p u.result (expr ds ls u args)

def resolution (w : World) (notes : List Note) (ns : Namespace) (ds : List (Need s)) :
    Source.Resolution w.frag s where
  ns := ns
  valid p g k := Adapter.KeyReference w.frame ns p g k ∧
    ∃ key, ns.Resolves (Elaboration.components p) key ∧ (signatures notes).lookup key = none ∧
      Adapter.Constrained.marked ns key = false ∧ Classes.Adapter.reserved ns (.ident p) = false
  inserted := Inserted (w := w) (notes := notes) (ns := ns) ds
  numeral := Adapter.Lifted w.frame ns

def identifier (w : World) (notes : List Note) (ns : Namespace) (ds : List (Need s))
    (sample : Assignment s.params.sizes.length) (ls : Locals s) (p : Surface.Path) (ex : Source.Expected s.params.Ty) :
    Check (Source.Grouped (resolution w notes ns ds) ls (.ident p)) :=
  let sp := p.root.span
  match free : ls.findFinIdx? (fun x => x.1 == p.root.val) with
  | some i =>
    if plain : p.rest = [] then .ok ⟨_, none, Source.var ls i, .var plain free⟩
    else reject sp "unsupported projection on a local"
  | none => do
    let ⟨key, hk⟩ ← ns.resolve sp (Elaboration.components p)
    match sig : (signatures notes).lookup key with
    | some _ =>
      let u ← select w notes ns p s.scheme.ranges ex
      let xs ← Elaboration.gather (prepare ds ls u sample)
      let args := fun ν ok i => xs i ν ok
      return ⟨_, none, expr ds ls u args, .inserted free (.mk u args)⟩
    | none =>
      if plain : Adapter.Constrained.marked ns key = false ∧ Classes.Adapter.reserved ns (.ident p) = false then
        let reserved := fun y => w.rules.any fun r => r.reserved ns (.ident y)
        let ⟨g, k, hg⟩ ← Adapter.resolveGuarded w.frame ns s reserved p ex
        return ⟨_, k, g.expr, .global free ⟨hg, key, hk, sig, plain⟩⟩
      else reject sp "unaccounted class constraints in symbolic body"

end Silmaril.Logic.Lem.Numeric.Class.Qualified
