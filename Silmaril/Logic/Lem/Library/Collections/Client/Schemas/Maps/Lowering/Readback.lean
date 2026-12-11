module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Applications
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Applications

/-! # Read the same linked assertion into two native terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
open Core Elaboration Literals

variable {w : World} (i : Input w) (c : Test)

theorem application_value (f : Definition i c.q) (x : Operands c i) :
    i.v (application c i f x) = c.result .corrected :=
  Proofs.application_value c i f x

theorem Native.assertion_value {D : TypeModel} {B : Native.Tables Native.instanceNB D}
    (ok : Native.Updates B) (isa : Bool) (r : Native.Reading) :
    Native.eval B (Native.assertion c isa r) = c.result r :=
  Proofs.assertion_value c B isa ok r

/-- Use the checked scalar basis, not the position of the numeral. -/
def literal? (n : Nat) (u : Raw w) : Option {v : Atom i .nat // v.out = n} := do
  let k ← number? i [n] u
  if e : (show Nat from k.out) = n then return ⟨k, e⟩ else none

def operands? (dk dv m : Raw w) : Option (Operands c i) := do
  let .app (.app (.app (.app _ d) k) _) (.app (.app (.app (.app _ e) l) _) (.app _ z)) := m | none
  let x ← literal? i 36 k
  let y ← literal? i 16 l
  let u ← slot? i .mapInsert
  let a : Atom i .bool := ⟨.bool c.first, c.first, rfl⟩
  let b : Atom i .bool := ⟨.bool c.second, c.second, rfl⟩
  let base := zero (a := .bool) (← slot? i .mapEmpty) (← dict? z)
  let v := put u (← dict? d) x.val a (put u (← dict? e) y.val b base)
  have law : i.v v.term = c.table := by
    rw [v.law]
    change Map.read (K := Nat) (((∅ : Finite Bool).insert (show Nat from y.val.out) c.second).insert
      (show Nat from x.val.out) c.first) = _
    erw [x.property, y.property, Map.read_insert, Map.read_insert, Map.read_empty]; rfl
  return ⟨← dict? dk, ← dv.check Fin.elim0 (dict .bool), v.term, law⟩

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss)
    (ready : d.prepared.collections?.isSome)

/-- Keep the actual typed obligation, its ordinary operator and both
operands. The entire source comparison is independent of the model. -/
structure Paired (key : Key) where
  goal : Shallow.NamedObligation d.development key
  test : Test
  op : Definition (inputs d ready) test.q
  operands : Operands test (inputs d ready)
  shape : (matches? _ goal.claim.sentence (formula (application test (inputs d ready) op operands))).isSome

/-- Infer only a candidate from the spine. Compare with the original
sentence before any unfolding of the two operators. -/
def pair? (defs : Definitions (inputs d ready)) (key : Key) : Option (Paired d ready key) := do
  if h : (d.development.obligation? key).isSome then
    let g := Shallow.namedObligation d.development key h
    let s := g.claim.sentence
    let some raw := body? {s with body := Directives.Linker.beta s.body} | none
    let (negative, call) : Bool × Raw d.development.world := match raw with
      | .app (.app (.app _ v) (.bool false)) (.bool true) => (true, v)
      | _ => (false, raw)
    let .app (.app (.app (.app (.global ref) dk) dv) (.lam _ (.lam _ p))) m := call | none
    let .definition name := d.development.world.observe _ ref.sym | none
    let some q := [Quant.all, .any].find? (fun q => q.key == name) | none
    let inverse := match p with | .var _ => false | _ => true
    let .app (.app _ (.bool a)) (.app (.app _ (.bool b)) _) := m | none
    let c : Test := ⟨q, negative, inverse, a, b⟩
    let i := inputs d ready
    let some x := operands? i c dk dv m | none
    let f := defs.get c.q
    if ok : (matches? _ s (formula (application c i f x))).isSome then return ⟨g, c, f, x, ok⟩ else none
  else none

variable {d ready} {k : Key} (a : Paired d ready k)

/-- Reuse signed source, origin and definition-preserving target transport. -/
def Paired.certificate : Certificate d k :=
  let i := inputs d ready
  let obs := decided i ⟨application a.test i a.op a.operands, _, application_value i a.test a.op a.operands⟩
  let eq := (matches? _ a.goal.claim.sentence obs.sentence).get a.shape
  ⟨a.goal, a.test.result .corrected, (eq.down _).trans obs.correct⟩

namespace Native
open Standard.VerifiedTargets.Emitted

/-- Check a separately supplied scoped operation tree against the
requested lowering. No symbol or operand can be replaced on the
strength of an accidental agreement of Boolean results. -/
def read? {s : Instance} {τ : Ty 0} (expected : Term (F s) Fin.elim0 τ) (raw : Core.Linked (F s) 0 0) :
    Option {u : Term (F s) Fin.elim0 τ // u.erase = raw ∧ u = expected} := do
  let ⟨eq⟩ ← Directives.Linker.sameSyntaxWith Ground.symbolEq expected.erase raw
  return ⟨expected, eq, rfl⟩

end Native

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
