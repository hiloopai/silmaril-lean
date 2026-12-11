module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Standard

/-! # Check symbolic forwarding without sampling a method at a ground length -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary
open Elaboration (World Namespace)
variable {w : World} {c : Context w} {ns : Namespace} {m : Surface.Relation}

def domain? (c : Context w) (ns : Namespace) (m : Surface.Relation) (fuel := 256) : Option (Domain c ns m) := do
  let b ← (headers ns (c.lookup ns) [m] fuel).toOption
  let ν ← Numeric.Adapter.witness? b.base.scheme.ranges
  match ds : b.needs, xs : b.args (0 : Fin 1) with
  | [d], [a] =>
    have typed := b.typed (0 : Fin 1)
    return ⟨b.base, a, d, by rw [xs] at typed; exact typed, ds ▸ b.classes (0 : Fin 1),
      b.predicates, ⟨ν.val, ν.property⟩⟩
  | _, _ => none

def row? : (r : Surface.Rule) → Option {x : Row // x.source = r}
  | ⟨l, [(x, none)], ⟨g, .app ⟨f, .ident p⟩ ⟨s, .ident ⟨a, []⟩⟩⟩, name, [⟨j, .ident ⟨z, []⟩⟩]⟩ =>
    some ⟨⟨l, x, g, f, p, s, a, name, j, z⟩, rfl⟩
  | _ => none

def decideForward {ms} (b : Headers ns (c.lookup ns) ms) {p}
    (u : Numeric.Class.Qualified.Head w c.notes ns p b.base) (i : u.Index) (j : Fin b.needs.length) :
    Decidable (b.forwards u i j) := by
  unfold Headers.forwards
  generalize u.need i = x, b.needs.get j = y
  cases x <;> cases y <;> dsimp <;> infer_instance

def guard? (b : Domain c ns m) (r : Row) : Option (Guard b r) := do
  if h : r.target.val = m.name.val ∧ (locals b r).Nodup ∧ (locals b r).finIdxOf? r.fn.root.val = none ∧
      r.first.val = r.binder.val ∧ r.last.val = r.binder.val then
    let u ← (Numeric.Class.Qualified.select w c.notes ns r.fn b.base.scheme.ranges
      {result := some (.arr b.arg .bool)}).toOption
    letI (i : u.Index) : Decidable (b.header.forwards u i (0 : Fin 1)) := decideForward b.header u i (0 : Fin 1)
    if ok : u.result = .arr b.arg .bool ∧ u.sig.needs.length = 1 ∧
        ∀ i, b.header.forwards u i (0 : Fin 1) ∧ u.domain i = b.need.dict then
      return ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, u, ok.1, ok.2.1, ok.2.2⟩
    else none
  else none

def supply (t : Surface.Target) (fuel := 256) : Supply t := fun w c s d pub _ =>
  match h : d.val with
  | .relations ts [m] [clause] => do
    let some b := domain? c s.visible m fuel | none
    let some ⟨r, eq⟩ := row? clause | none
    let some u := guard? b r | none
    if on : w.rules.isSome then
      u.family.check? (s := s) t (ts := ts) (by rw [eq]; exact h) pub
        (u.admitted w.runtime (w.dataLaw on) (w.listsLaw on))
    else none
  | _ => none

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary
