module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms

/-!
# Necessary conditions for separating record equations

New results for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
See NOTICES/KrishnaswamiSSA for the attribution and pinned revision.
-/

@[expose] public section
namespace SSA.RecordObstruction
open SepAlg
variable {W : Type} [SepAlg W]

/-- Parts in the given domain that can be framed to the same whole.
The two frames need not be equal. -/
def Edge (D : Set W) (p q : W) : Prop :=
  p ∈ D ∧ q ∈ D ∧ ∃ w f g, Join f p w ∧ Join g q w

/-- Some connected component of the union reaches both exclusive domains. -/
def Crosses (X Y : Set W) : Prop :=
  ∃ p ∈ X \ Y, ∃ q ∈ Y \ X, Relation.ReflTransGen (Edge (X ∪ Y)) p q

end SSA.RecordObstruction
