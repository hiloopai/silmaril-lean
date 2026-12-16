module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/-! View compatibility for Neel Krishnaswami's *ssa-v2*, parallel §9.
New Silmaril conditions. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison
open RA

/-- Every view stored in the first part fits the second part's histories. -/
def Cross {A V : Type} (p w : Store A V) : Prop :=
  ∀ a c U, p.val a = some c → c.HasView U → Fits w U

/-- Each history has an initial message. This is independent of the
requirement that every stored view point to an existing message. -/
def HasZero {A V : Type} (w : Store A V) : Prop :=
  ∀ x H, w.val x = some (.hist H) → H.msg 0 ≠ none

end SSA.SeparationComparison
