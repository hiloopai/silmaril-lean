module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms

/-! # Rigid uses of polymorphic relation auxiliaries in source expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
open Core Elaboration

inductive Use where
  | rigid (params : List String)
  | constructor

/-- The pin registers the checker and mode descriptors with free rigid
variables. Its generated constructor names are internal to the backend. -/
def use? (x : String) : Surface.DeclNode → Option Use
  | .relations _ rs rules => rs.findSome? fun r => do
    let ps ← parameters r.scheme.quant
    guard (!ps.isEmpty)
    if r.check.any (·.val == x) || r.functions.any (·.1.val == x) then return .rigid ps
    guard (r.witness.isSome && rules.any fun a =>
      a.relation.val == r.name.val && a.name.val ++ "_witness" == x)
    return .constructor
  | _ => none

mutual

/-- Match canonical keys, including qualified imports and aliases. -/
def atKey (k : Key) : Namespace → Option Use
  | .table _ _ ms info =>
    (info.sources.findSome? fun (key, d) => if key == k then use? (k.getLastD "") d else none) <|>
      inModules k ms

def inModules (k : Key) : List (String × Namespace) → Option Use
  | [] => none
  | (_, ns) :: ms => atKey k ns <|> inModules k ms

end

def reserved (ns : Namespace) : Surface.ExprNode → Bool
  | .ident p => (ns.resolve p.root.span (components p)).toOption.any fun k => (atKey k.val ns).isSome
  | _ => false

/-- Reserve the occurrence before whole-expression inference. The
ordinary global lowering still has to prove lexical and world lookup. -/
def policy (t : Surface.Target) : Rules := { Adapter.policy t with reserved }

theorem owns (t : Surface.Target) : OwnsRelations (policy t) := policy_owns t

def reference (w : World) : ExpressionHook w
  | ns, ps, _, ls, _, ⟨span, .ident p⟩, _ => do
    if hl : ls.finIdxOf? p.root.val = none then
      let ⟨key, hk⟩ ← (ns.resolve span (components p)).toOption
      match ← atKey key ns with
      | .constructor => some (reject span "internal polymorphic witness constructor")
      | .rigid names => some do
        match found : w.lookup key with
        | none => reject span "missing generated auxiliary"
        | some ⟨ty, c⟩ =>
          if arity : ty.arity = names.length then
            let args ← Generation.gather fun i : Fin ty.arity => do
              let some j := ps.finIdxOf? (names.get (i.cast arity))
                | reject span "generated auxiliary requires its rigid type parameters"
              return j
            let r : Ref w.frag ps.length := ⟨ty, c, fun i => .param (args i)⟩
            return ⟨r.type, .global r, .global r hl hk found⟩
          else reject span "generated auxiliary has a different scheme"
    else none
  | _, _, _, _, _, _, _ => none

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
