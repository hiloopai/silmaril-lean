module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms

/-! # Regression: a named RTL table elaborates into the syntactic class

- `pollRTL3_oneRequest`: every block of the written RTL table is
  `x := f(a); β` with `β` call-free, checked by evaluation.
- `pollRTL3_elaborate`: `NamedFlat.elaborate` accepts the table with exit
  `[3]` and no captures. The result's entry and blocks are exactly those of
  the flat graph `poll3G` from the SSA regression.
- `pollRTL3_blocks`: every compiled block is a syntactic one-request block,
  by `elaborate_oneRequest'`.

The SSA converse `poll3_poll1_iff_syntactic` therefore applies to the
graph elaborated from this RTL table. The observations in that converse are
SSA region observations under the choice primitives, not RTL runs; see
`NamedFlat/OneRequest/Thms.lean` for the missing carrier transport.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.OneRequestExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (oneRequestBlock)
open LambdaSSA.Acyclic.FlatLetCase.OneRequestExample (poll3G)

theorem pollRTL3_oneRequest : pollRTL3.oneRequestBlocks = true := rfl

theorem pollRTL3_elaborate :
    ∃ g, elaborate pollRTL3 [3] Fin.elim0 = some g ∧ g.entry = poll3G.entry ∧ ∀ j, g.block j = poll3G.block j :=
  ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩

theorem pollRTL3_blocks {g} (accepted : elaborate pollRTL3 [3] (Fin.elim0 : Fin 0 → Nat) = some g)
    (j : Fin pollRTL3.blocks.length) : oneRequestBlock (g.block j) = true :=
  elaborate_oneRequest' pollRTL3 [3] Fin.elim0 accepted pollRTL3_oneRequest j

end Silmaril.Isotope.Bridge.NamedFlat.OneRequestExample
