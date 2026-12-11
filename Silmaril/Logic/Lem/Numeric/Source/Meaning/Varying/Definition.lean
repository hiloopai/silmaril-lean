module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Binding

/-! # Original numeric operands and their compiled families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (Frame World Scope)

/-- The complete symbolic body comes from a checked declaration in
the preceding frame. In particular the dictionary prefix is retained. -/
inductive Checked (s : Scope) (x : String) (rhs : Surface.Expr) :
    (w : Frame) → (sig : Signature) → sig.scheme.Body w.frag → Prop where
  | plain {w} (b : Adapter.Body w s.visible rhs (s.familySpecs.lookup x)) :
      Checked s x rhs w b.sig b.term
  | qualified {w : World} {i : Adapter.Constrained.Site w} (b : Adapter.Constrained.Body i s x rhs) :
      Checked s x rhs w.frame b.sig.lower b.term

/-- One forest for the operand after the equal sign. The header closes
it over the written parameters. Changing the model never reruns name
resolution or chooses new trees. -/
structure Definition (T : Core.TypeModel) (s : Scope) (x : String) (b : Surface.Binding Surface.Expr)
    (rhs : Surface.Expr) (v w : Frame) where
  binding : Whole.Binding T s x b rhs v w
  trees : binding.Forest
  term : binding.signature.scheme.Body w.frag
  checked : Checked s x rhs w binding.signature term
  reference : binding.Matches trees
  agrees : ∀ M : Incoming w, data w M → (∀ ν ok, payloads w M ν ok term) →
    binding.value trees M = binding.signature.scheme.denote (atModel binding.types M) term

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
