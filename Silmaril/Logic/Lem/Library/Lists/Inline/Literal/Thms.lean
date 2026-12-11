module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Literal.Defs
public import Silmaril.Logic.Lem.Library.Lists.Inline.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline.Literal

/-! # An equation certificate for the parsed Isabelle reverseAppend inline -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Literal
open Core Recursion.Spine

theorem compiles (d : Op) : (compile (arms d)).isSome = true :=
  Proofs.compiles d

@[expose] def compiled (d : Op) : Compiled (arms d) := (compile (arms d)).get (compiles d)

local instance : TypeModel := world.types

theorem value {d : Op} (q : Compiled (arms d)) (δ : TyEnv 1) :
    (body q).value world.runtime δ = expected d :=
  Proofs.value q δ

theorem agrees (a : Compiled (arms .append)) (b : Compiled (arms .reverse)) :
    (replacement (body a) (body b)).term.value (ready (body a) (body b)).runtime =
      (ready (body a) (body b)).runtime _ (.inl (.inr .fresh)) :=
  Proofs.agrees a b

@[expose] def installed := ready (body (compiled .append)) (body (compiled .reverse))

/-- Both compilers run on the parsed arms. The equation is for the
elaborated inline and the canonical symbol at its preceding scope. -/
@[expose] def certificate : Directives.Linker.Verified
    installed visible ["List", "reverseAppend"] (rhs true) :=
  ⟨binarySig, replacement _ _, .inl (.inr .fresh), by rfl, agrees _ _⟩

/-- Use Denotes.instances for open instances at arbitrary later sites. -/
theorem after {v : Elaboration.World} (e : Elaboration.Extension installed v) :
    Directives.Linker.Denotes v.frame v.frame ["List", "reverseAppend"] certificate.sig
      (certificate.checked.term.map e.hom) := by
  have h : Directives.Linker.Denotes installed.frame installed.frame ["List", "reverseAppend"] certificate.sig
      certificate.checked.term :=
    ⟨rfl, certificate.symbol, certificate.lookup, certificate.eqn.symm⟩
  exact h.map (.id installed) e

end Silmaril.Logic.Lem.Library.Lists.Inline.Literal
