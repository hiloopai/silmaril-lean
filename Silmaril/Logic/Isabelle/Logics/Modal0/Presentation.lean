module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Encoding
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Encoding

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Modal0

theorem encode_injective : Function.Injective Encode.judgment :=
  Proofs.Logic.Isabelle.Logics.Modal0.injective

def code : Judgment ↪ Nat := ⟨Encode.judgment, encode_injective⟩

def sentence := Ground.sentence code

def axioms (c : Calculus) : Isabelle.Axioms := Ground.axioms (system c) code

theorem axioms_ne_bot (c : Calculus) : axioms c ≠ ⊥ :=
  Ground.rules_ne_bot sentence (D := system c) (Step.star0 .left)

end Silmaril.Logic.Isabelle.Logics.Modal0
