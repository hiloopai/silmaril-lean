module

public import Silmaril.Languages.Rust.Relations.Defs

public section

namespace Silmaril.Languages.Rust.Relations

/-- Sequencing a fragment identity before a relation restricts its source. -/
@[simp] theorem mem_fragment_comp {AST Out : Type*} {accepted : Set AST} {R : SetRel AST Out}
    {ast : AST} {out : Out} : (ast, out) ∈ (fragment accepted).comp R ↔
      ast ∈ accepted ∧ (ast, out) ∈ R := by
  constructor
  · rintro ⟨middle, ⟨heq, h⟩, hout⟩
    exact ⟨h, (show ast = middle from heq) ▸ hout⟩
  · rintro ⟨h, hout⟩; exact ⟨ast, ⟨rfl, h⟩, hout⟩

end Silmaril.Languages.Rust.Relations
