module

public import Silmaril.Calculi.ForspElgot.ITree.Thms
public import Silmaril.Calculi.ForspMetaTree.Tree
public import Silmaril.Proofs.Calculi.ForspMetaTree.Loop

/-! # Reifying the guest events of the host program -/

public section
namespace Silmaril.Calculi.ForspMetaTree.Proofs
open Elgot.ITree Forsp
open ForspITree (Outcome Event denote)

variable {S D P W : Type} [DecidableEq S] (g : Rules S W) (c : ListConfig S D P W)

theorem hidden : hide g c =
    Functor.map (f := Tree (Event S D P W)) encode (denote g c) := by
  unfold hide
  rw [ForspElgot.fold_denote, execute, ForspElgot.denoteConfig_request]

omit [DecidableEq S] in
theorem decodeEncode (o : Outcome S D P W) : decode (encode o) = some o := by
  cases o <;> rfl

theorem equalTrees : internal g c = denote g c := by
  unfold internal
  rw [hidden, bind_map_left]
  simp only [decodeEncode, bind_pure]

end Silmaril.Calculi.ForspMetaTree.Proofs
