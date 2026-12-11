module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Variant

/-! # Recovering constructor equations from the checked Isabelle selection -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant

open Core Datatype.Adapter

variable {ss : Elaboration.Sources} (d : Standard.Linked .isabelle ss)

theorem exported (g : Schema) (src : d.source.inputs.any (declares g))
    (ordinary : g.header.modulePath ≠ ["Machine_word"]) (unique : Unique d.prepared.groups g) :
    Exported d.development.world g :=
  Proofs.exported d g src ordinary unique

/-- Check only syntax. The declaration and unique allocated layout
justify the final symbols even in a development with further imports. -/
def exports? (expected : List TypeCtor → Schema) :
    Option {old // Exported d.development.world (expected old)} := do
  let g ← Library.Structural.findGroup d.prepared.groups expected
  let k := expected g.val
  if ok : d.source.inputs.any (declares k) ∧ k.header.modulePath ≠ ["Machine_word"] ∧ Unique d.prepared.groups k
  then return ⟨g.val, exported d k ok.1 ok.2.1 ok.2.2⟩
  else none

variable {w : Elaboration.World} {g : Schema} (E : Exported w g)
  {i : g.header.Index} {c : g.group.Tag i} {x : String} {z : w.frag.Const (scheme g.group i c)}

/-- Use the exact canonical lookup from the import table. -/
theorem Exported.atSymbol (size : g.header.lengths = 0)
    (name : (g.group.body i).constructorName c = some x)
    (found : w.lookup (g.header.modulePath ++ [x]) = some ⟨_, z⟩) :
    letI := w.types
    ∀ δ xs, Curried.uncurry δ _ _ (w.runtime _ z δ) xs = E.layout.make anchor δ i c xs := by
  have h := E.exports _ _ _ name; simp only [Datatype.Adapter.Exports, size, ↓reduceIte] at h
  obtain ⟨z', k, law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (k.symm.trans found))).2; exact law

end Silmaril.Logic.Lem.ToIsabelle.Variant
