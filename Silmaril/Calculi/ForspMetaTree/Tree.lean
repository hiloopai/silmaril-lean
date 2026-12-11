module

public import Silmaril.Calculi.ForspElgot.ITree.Defs
public import Silmaril.Calculi.ForspMetaTree.Defs

/-! # Interpreting host requests in the guest event alphabet -/

@[expose] public section
namespace Silmaril.Calculi.ForspMetaTree
open Forsp Elgot.ITree
open ForspITree (Event denote)
open ForspElgot (eventHandler request)

variable {S D P W : Type} [DecidableEq S] (g : Rules S W)

/-- Fold the open tree of the host program. Administrative words are pure.
Each invocation triggers one guest event with every reply still open. -/
noncomputable def hide (c : ListConfig S D P W) : Tree (Event S D P W) (HostOutcome S D P W) :=
  Interpret.fold (eventHandler (forward g request)) (denote ForspMeta.rules (start c))

/-- Read the returned guest outcome. The malformed-result case is
unreachable from `start`, by the stronger equality before decoding. -/
noncomputable def internal (c : ListConfig S D P W) :
    Tree (Event S D P W) (ForspITree.Outcome S D P W) :=
  hide g c >>= fun out => match decode out with
    | some r => pure r
    | none => diverge

end Silmaril.Calculi.ForspMetaTree
