module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic

/-! # Follow the source conditionals and the compiled natural-number cases -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic

open Core Standard.VerifiedTargets.Emitted

abbrev eval {a} (v : Closed F a) := @Term.value _ Native.D _ _ model v Fin.elim0

def compare : F.SymbolEq := Ground.symbolEq.sum (fun _ _ _ => none)

def same? {a} (x y : Closed F a) : Option (PLift (x = y)) :=
  (Directives.Linker.sameSyntaxWith compare x.erase y.erase).map
    fun h => ⟨Term.erase_injective h.down⟩

variable {t ss} (d : Standard.Linked t ss)

abbrev prop := Closed d.development.world.frag .bool
abbrev run (u : prop d) : Bool :=
  @Term.value _ d.development.world.types _ _ d.development.world.runtime u Fin.elim0

def cond : Closed d.development.world.frag (.arr .bool (binary .bool)) :=
  (Data.cond .bool).map d.development.world.data

structure If (u : prop d) where
  test : prop d
  yes : prop d
  no : prop d
  form : u = .app (.app (.app (cond d) test) yes) no

def if? : (u : prop d) → Option (If d u)
  | .app (a := .bool) (.app (a := .bool) (.app (a := .bool) f test) yes) no => do
    let e ← Directives.Linker.sameSyntaxWith d.development.world.symbolEq f.erase (cond d).erase
    return ⟨test, yes, no, congrArg (fun a => Term.app (.app (.app a test) yes) no) (Term.erase_injective e.down)⟩
  | _ => none

def If.pick {d : Standard.Linked t ss} {u} (p : If d u) := if run d p.test then p.yes else p.no

def casesAt (isa : Bool) (n : Closed F .nat) (z : Closed F .bool) (s : Closed F stepTy) : Closed F .bool :=
  if isa then .app (.app (.app (head .casesIsa) z) s) n
  else .app (.app (.app (head .casesHol) n) z) s

structure Case (u : Closed F .bool) where
  isa : Bool
  seed : Closed F .nat
  zero : Closed F .bool
  succ : Closed F stepTy
  form : u = casesAt isa seed zero succ

def case? : (u : Closed F .bool) → Option (Case u)
  | .app (a := .nat) (.app (a := .arr .nat .bool) (.app (a := .bool) f z) s) n => do
    let e ← same? f (head .casesIsa)
    return ⟨true, n, z, s, congrArg (fun a => Term.app (.app (.app a z) s) n) e.down⟩
  | .app (a := .arr .nat .bool) (.app (a := .bool) (.app (a := .nat) f n) z) s => do
    let e ← same? f (head .casesHol)
    return ⟨false, n, z, s, congrArg (fun a => Term.app (.app (.app a n) z) s) e.down⟩
  | _ => none

/-- A local operand for beta reduction. It is absent from the readback table. -/
def predecessor (n : Nat) : Closed F .nat :=
  .global ((Ground.ref (@Op.ty Native.D) ⟨"", "", .nat, n⟩).map Hom.right)

def Case.pick {u} (c : Case u) : Closed F .bool :=
  match (show Nat from eval c.seed) with
  | 0 => c.zero
  | n + 1 => Directives.Linker.beta (.app c.succ (predecessor n))

/-- Record actual branches. The conditions can differ between the two
compilations, but the final relation and both operands must match. -/
inductive Steps : prop d → Closed F .bool → prop d → Closed F .bool → Type
  | done {v u} : Steps v u v u
  | next {v u s n} (b : If d v) (c : Case u) (rest : Steps b.pick c.pick s n) : Steps v u s n

structure Path (v : prop d) (u : Closed F .bool) where
  source : prop d
  target : Closed F .bool
  steps : Steps d v u source target

def path (v : prop d) (u : Closed F .bool) : Nat → Path d v u
  | 0 => ⟨v,u,.done⟩
  | fuel + 1 =>
    if let some c := case? u then
      if let some b := if? d v then
        let p := path b.pick c.pick fuel
        ⟨p.source, p.target, .next b c p.steps⟩
      else ⟨v,u,.done⟩
    else ⟨v,u,.done⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
