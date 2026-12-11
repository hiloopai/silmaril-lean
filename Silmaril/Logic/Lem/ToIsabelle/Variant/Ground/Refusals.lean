module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Guarded
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Negative controls for automatic specialization of nominal patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
open Core Datatype.Indexed.Ground.Client
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before after ids patterns

/-- In the actual saved body keep the first tag, both branches and
the binder. Omit the rest of the nested condition. -/
def dropInner? {w v : Elaboration.World} {n : Nat} {ns : Names w.types v.types n}
    (go : Translator (w := w) (v := v) ns) (key : Elaboration.Key) : Option Bool := do
  let ⟨a, s⟩ ← load? w key
  let .lam dom (.app (.app (.app (.global c) p) y) z) := s.body.erase | none
  let .app (.app (.app (.global _) t) _) (.bool false) := p | none
  let u := Linked.lam dom (Guard.iteTree c t y z)
  guard (u.check Fin.elim0 a).isSome
  return (go u).isSome

def outerOnly? := dropInner? patterns.translate? ["Client", "read"]

/-- This mutation is still well typed. The outer tag cannot justify
selecting the payload of the inner Load. -/
theorem missing_guard : outerOnly? = some false := by lem_rfl

/-- Two variables of exactly the same nominal type. Only the first
is tested. Either can be passed to the selector in Core. -/
def probe (i : Fin 2) : Guard.Tree sw 2 :=
  let cond := (Binding.cond ids lib reg .bool).src
  let snd := (Binding.snd ids lib reg .bool .bool).src
  Guard.iteTree cond (.app (.global (tag Programs.load).src) (.var 0))
    (.app (.global snd) (.app (.global loadField.src) (.var i))) (.bool false)

theorem probe_typed (i : Fin 2) : ((probe i).check (fun _ => ids.src Programs.k) .bool).isSome := by lem_rfl

def probe? (i : Fin 2) : Bool :=
  (Guard.step? patterns (fun _ => child) [] (probe i)).isSome

theorem exact_guard : probe? 0 = true ∧ probe? 1 = false := ⟨by lem_rfl, by lem_rfl⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
