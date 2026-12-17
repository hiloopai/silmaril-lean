module

public import Silmaril.SSA.MixedWholeCAS.Typing.Thms
public import Silmaril.SSA.CASChoiceTyping.Thms

/-! A closed client at Neel Krishnaswami's atomic stage. The counter
protocol permits numbers and deposits the empty part. -/

@[expose] public section

namespace SSA.MixedWholeCAS.Example

open Nom RAV RAV.Atomic Designated.RAV.Atomic Designated.Ref
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]
noncomputable section

abbrev family := specs (iThr A) Counting.iapp Counting.iapp_smul

/-- The result includes the fresh location and the actual CAS reply. -/
abbrev result : sig.Ty := .prod (.base .loc) (.sum (.base .val) .unit)

/-- A child receives and returns half the counter token. -/
abbrev half : FmlIn (iThr A) [.base .loc] := CASChoice.share₁ (CASChoice.standard A)

/-- Return the whole token at the result address. -/
def whole : CAssn (iThr A) [result] where
  sat γ := atE (iThr A) 1 γ.2.1 .counter
  smul_mem π _ _ h := atE_smul π h

abbrev loc : sig.Ty := .base .loc
abbrev tid : sig.Ty := .base .tid
abbrev reply : sig.Ty := .sum (.base .val) .unit

def zero : Tm sig .pure [] (.base .val) := .pop (Std.SPOp.num 0) .unit

def publish : Tm sig .pure [loc] (.prod loc (.base .val)) :=
  .pair (.var .z) (.pop (Std.SPOp.num 1) .unit)

def compare : Tm sig .pure [tid, loc] (.prod loc (.prod (.base .val) (.base .val))) :=
  .pair (.var (.s .z)) (.pair (.pop (Std.SPOp.num 1) .unit) (.pop (Std.SPOp.num 2) .unit))

def answer : Tm sig .pure [reply, tid, loc] result := .pair (.var (.s (.s .z))) (.var .z)

/-- Allocate zero. Exchange one in a child, join, then compare with
one and write two. The program returns both the address and the reply. -/
def program : CTm (iThr A) [] .nil (.arr result) .reg :=
  .op (.inr .allocAt) zero <|
  .fork (half A) (half A) (.op (.inr .xchg) publish (.app .stoup .unit)) <|
  .join (.var .z) <| .op (.inr .cas) compare (.app .stoup answer)

/-- The source denotation after dropping thread annotations. -/
abbrev start := St.init (Tree.forget ((program A).den ()))

end
end SSA.MixedWholeCAS.Example
