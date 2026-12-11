module

import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Tests
open Core Elaboration Pattern.Linker Reconstruction.Expression
open scoped Shallow

private def ns : Namespace := .mk [] [] []
private def w := World.start (Pattern.Linker.rules .hol .unit) .unit
private def lib : Imports w.frame := imports (.refl (rulesWith .standard .hol .unit)) rfl rfl
private def varPat (x : String) : Surface.Pattern := ⟨default, .app ⟨⟨default, x⟩, []⟩ []⟩

/-- Same type on both components makes interchanging them well-typed. -/
private def cb (mark : String) : Surface.ExprNode :=
  .lambda [⟨default, .tuple [varPat "k", varPat "x"]⟩]
    ⟨default, .tuple [ident default mark, ⟨default, .app (ident default "walk") (ident default "x")⟩]⟩

private abbrev γ : Ctx 0 1 := Ctx.push Fin.elim0 (.arr .bool .bool)
private def term : Term w.frag γ (.arr (.prod .bool .bool) (.prod .bool .bool)) :=
  retain w.data .bool (.var 0)
private def proof? (k : String) :=
  Read.read w ns (Labels.code w) (Labels.ok .standard w)
    (Labels.propose (P := .standard) lib () (synth w ns [] 32)).step 32 ["walk"] γ (cb k) term

set_option maxRecDepth 48000
example : (proof? "k").isSome = true := by lem_rfl
example : (proof? "x").isSome = false := by lem_rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Tests
