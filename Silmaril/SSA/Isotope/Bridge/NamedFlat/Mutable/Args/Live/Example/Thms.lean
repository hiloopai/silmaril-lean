module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Example

/-! # Regression: a selected and an unselected register at the exit

The selection is `a` at every exit. The exposed exit type is
`unit × ((unit + unit) × unit)`: the original payload `()` and the final `a`.

- The source checks:
  - `liveS'`, `keepS'`, `bS'`: the live-out tables have the registers `b`,
    `a` after the external entry argument `p`;
  - `live_typed'`, `keep_typed'`, `b_typed'`: they type at the exposed
    signature. This is derived from the typed sources (`liveDrop_typed'`,
    `keepDrop_typed'`, `bDrop_typed'`) and the exit invariant (`live_inv'`,
    `keep_inv'`, `b_inv'`), without checking the live-out tables;
  - the `*_accepted'` lemmas: every table is accepted.
- `live_keep_invalid'`: `liveR` writes the reply to `a` and `keepR` does not.
  They make the same request and leave through the same exit with the same
  payload, but their final `a` differs (`choiceObsLive_live_ne_keep'`). With
  the live-out, they are not compiled-valid.
- `live_keep_drop_valid'`: with the final store dropped, the same pair is
  compiled-valid.
- `live_b_valid'`: `liveR` and `bR` differ only in the final value of the
  unselected `b`. With the live-out `a`, they are compiled-valid: `b` is not
  observed.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)

local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

/-- The live-out tables' layout, from the sources. -/
def liveS' : LiveSource Reg Reg QL liveR regs (N 10) (liveNames fields) := liveS
def keepS' : LiveSource Reg Reg QL keepR regs (N 10) (liveNames fields) := keepS
def bS' : LiveSource Reg Reg QL bR regs (N 10) (liveNames fields) := bS

theorem liveDrop_typed' : argsTypedD liveR exits regs ptys exitD (fun _ => none) = true := liveDrop_typed
theorem keepDrop_typed' : argsTypedD keepR exits regs ptys exitD (fun _ => none) = true := keepDrop_typed
theorem bDrop_typed' : argsTypedD bR exits regs ptys exitD (fun _ => none) = true := bDrop_typed
theorem live_inv' : liveInvD liveR regs ptys fields (fun _ => none) = true := live_inv
theorem keep_inv' : liveInvD keepR regs ptys fields (fun _ => none) = true := keep_inv
theorem b_inv' : liveInvD bR regs ptys fields (fun _ => none) = true := b_inv

theorem live_typed' :
    argsTypedD (attach (liveNames fields) liveR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  live_typed
theorem keep_typed' :
    argsTypedD (attach (liveNames fields) keepR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  keep_typed
theorem b_typed' :
    argsTypedD (attach (liveNames fields) bR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  b_typed

theorem liveR_accepted' :
    (compile (attach (liveNames fields) liveR) exits
      (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := liveR_accepted
theorem keepR_accepted' :
    (compile (attach (liveNames fields) keepR) exits
      (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := keepR_accepted
theorem bR_accepted' :
    (compile (attach (liveNames fields) bR) exits
      (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := bR_accepted
theorem liveR_drop_accepted' :
    (compile liveR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  liveR_drop_accepted
theorem keepR_drop_accepted' :
    (compile keepR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  keepR_drop_accepted

/-- **The selected register is observed.** -/
theorem choiceObsLive_live_ne_keep' (ch : Choice Unit QL) :
    choiceObsLive (false : Bool) ch liveR exits (liveNames fields) (fun _ => .inl .unit) PL ≠
      choiceObsLive (false : Bool) ch keepR exits (liveNames fields) (fun _ => .inl .unit) PL :=
  choiceObsLive_live_ne_keep ch

/-- **With the live-out `a`, `liveR` and `keepR` are not compiled-valid.** -/
theorem live_keep_invalid'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) liveR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) keepR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) liveR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) keepR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  live_keep_invalid accepted accepted' hg hg'

/-- **With the final store dropped, `liveR` and `keepR` are compiled-valid.** -/
theorem live_keep_drop_valid'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile liveR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile keepR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile liveR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile keepR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' :=
  live_keep_drop_valid accepted accepted' hg hg'

/-- **The unselected register is not observed**: with the live-out `a`,
`liveR` and `bR` are compiled-valid. -/
theorem live_b_valid'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) liveR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) bR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) liveR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) bR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' :=
  live_b_valid accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.LiveExample
