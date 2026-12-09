module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

/-- Sufficient primitive conditions for the unchanged local program's five
ordinary checks. `fr` below is a law about raw RF and co operands, not an
assumed verdict or an assumption about a CAT binding. -/
structure ForwardInputs {n : Nat} (η : Env n) : Prop where
  po : ∀ {a b}, η.active a = true → η.active b = true → η.rel .po a b = true → a < b
  initial : ∀ {a b}, η.active a = true → η.active b = true → η.set .i a = true → η.set .i b = false → a < b
  rf : ∀ {a b}, η.active a = true → η.active b = true → η.rel .rf a b = true → a < b
  co : ∀ {a b}, η.active a = true → η.active b = true → η.rel .co a b = true → a < b
  fr : ∀ {a b s}, η.active a = true → η.active b = true → η.active s = true →
    η.rel .rf s a = true → η.rel .co s b = true → a ≠ b → a < b
  noAsw : ∀ {a b}, η.active a = true → η.active b = true → η.rel .asw a b = false
  noRelease : ∀ {a}, η.active a = true → η.set .rel a = false ∧ η.set .acqRel a = false
  noSC : ∀ {a}, η.active a = true → η.set .sc a = false

end Silmaril.Cerberus.Bmc.Cat.RC11
