module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.Defs

/-! # Selected live-outs at the exits

`fields : K → List (V × Ty α)` selects, for each exit label, an ordered list
of typed registers whose final values become observable at that exit. A
common selection is `fun _ => sel`.

**The exposed exit signature** (`liveD`). Exit `i` keeps its index and its
original payload type `D i`, and adds the record of the selected registers:
`D i × (T₁ × (… × (Tₘ × unit)))`. The original payload and the register tuple
are separate components.

**The live-out table** is #8209's `LiveOut.attach`: every exit `br k v`
becomes `br k (v, (x₁, (…, (xₘ, ()))))`. Internal jumps, binders and requests
are unchanged.

**Live-out observations** (`choiceObsLive`). The actual mutable RTL run of
the original table, with each exit transfer projected by #8209's
`LiveOut.project`: the payload becomes the original payload and the selected
final values. `obs` then drops the final store, so no unselected register is
observed.

**The source witness** (`LiveSource source regs p names`). The layout and
entry assumptions of `EntrySource`, stated on the source:
- one-request rows, and one shared formal `p`;
- the entry `br L p`, with an external entry argument;
- the register support of the live-out table without `p` is exactly `regs`,
  pairwise distinct. The live-out reads count: a selected register that the
  source only writes is still an input of the live-out table.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (packL)
open LambdaSSA.Semantics.Interaction (mapTree mapTransfer liftPrim Event)
open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)

universe w

section Source

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **A source with selected live-outs**, entered by `br L p`. -/
structure LiveSource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) (names : K → List V) where
  hone : source.oneRequestBlocks = true
  hparam : ∀ item ∈ source.blocks, item.2.param = p
  hregs : (CFG.Cyclic.Versioning.registers (CFG.Cyclic.LiveOut.attach names source)).filter
    (fun reg => decide (reg ≠ p)) = regs.map Prod.fst
  hnodup : (regs.map Prod.fst).Nodup
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel (.var p))
  hlookup : source.blocks.lookup entryLabel = some entryBlock

end Source

/-- The selected names. -/
abbrev liveNames {V K : Type w} {α : Type} (fields : K → List (V × Ty α)) : K → List V :=
  fun k => (fields k).map Prod.fst

/-- **The exposed exit signature**: each exit keeps its index and original
payload, and adds the record of its selected registers. -/
abbrev liveD {V K : Type w} {α : Type} (exits : List K) (D : Fin exits.length → Ty α)
    (fields : K → List (V × Ty α)) : Fin exits.length → Ty α :=
  fun i => .product (D i) (packL ((fields exits[i]).map Prod.snd))

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- The actual mutable RTL run, with each exit's payload extended by the
selected final values. -/
noncomputable def choiceRunLive (pe : ε) (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    (names : K → List V) (store : V → Value (ULift.{1} (RAtom α Φ))) :
    Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (LambdaSSA.Semantics.Interaction.Transfer (RAtom α Φ)) :=
  mapTree (mapTransfer ULift.down)
    (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) graph store >>=
      fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs
        (CFG.Cyclic.LiveOut.project (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) names t))))

/-- **Live-out observations**: typed weak observations of the actual run with
the selected final values. -/
noncomputable def choiceObsLive (pe : ε) (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    (names : K → List V) (store : V → Value (ULift.{1} (RAtom α Φ))) (D : Ty α) :=
  LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs D
    ((choiceRunLive pe ch graph exits names store >>= fun out => pure (packedExitValue out.1 out.2)) :
      Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))

end Silmaril.Isotope.Bridge.NamedFlat
