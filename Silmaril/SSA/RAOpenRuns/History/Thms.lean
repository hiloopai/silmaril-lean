module

public import Silmaril.SSA.RAOpenRuns.History.Defs
import Silmaril.Proofs.SSA.RAOpenRuns.History

/-! Currency through synchronization and framed memory updates in Neel Krishnaswami’s RA model. -/

public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
variable {R : Over M Mem} {D D' B : Finset A} {σ σ' : Cfg A S W F X}
  {g g' z z' : Part A W F} {h h' : History A Mem} {i : Slot A} {r : Transfer A}
variable {cmd : Command S} {p p' f w' : W}

omit [Nominal A X] in
/-- Every supported whole admits a current open history. -/
theorem initial (R : Over M Mem) (hz : BigJoin (σ.part g) σ.slots z) (hs : supp z.1 ⊆ D) :
    Current R D σ g (History.init R z.1) :=
  Proofs.initial R hz hs

omit [Nominal A X] in
/-- Each new owner has the view needed on its new part. -/
theorem sync_current (hc : Current R D σ g h) (hd : D ⊆ D') (hm : r.Moves (owned σ g) (owned σ' g'))
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ'.part g') σ'.slots z') :
    Current R D' σ' g' (h.sync r) :=
  Proofs.sync_current hc hd hm hz hz'

/-- An allowed instruction lifts with its actual result and exactly the SC names. -/
theorem execute_exists (hc : R.CurAt (h.view i) p h.mem)
    (hv : supp (h.view i) ⊆ D) (hm : supp h.mem ⊆ D) (hb : Disjoint B D)
    (hj : Join p f (R.erase h.mem)) (hj' : Join p' f w')
    (ha : cmd.Allowed M D D' B p (R.erase h.mem) w') :
    ∃ h', Executes R i h p p' B cmd h' ∧ R.erase h'.mem = w' :=
  Proofs.execute_exists hc hv hm hb hj hj' ha

omit [Nominal A X] in
/-- Every such execution preserves currency, including on all foreign parts. -/
theorem execute_current (hc : Current R D σ g h) (hd : D ⊆ D')
    (hi : i ∈ σ.slots) (hs : σ'.slots = σ.slots)
    (he : owned σ' g' = Function.update (owned σ g) i p')
    (hf : BigJoin (owned σ g) (σ.slots.erase i) f)
    (hj : Join (owned σ g i) f (R.erase h.mem)) (hj' : Join p' f (R.erase h'.mem))
    (hp' : supp p' ⊆ D')
    (ha : cmd.Allowed M D D' B (owned σ g i) (R.erase h.mem) (R.erase h'.mem))
    (hx : Executes R i h (owned σ g i) p' B cmd h') : Current R D' σ' g' h' :=
  Proofs.execute_current hc hd hi hs he hf hj hj' hp' ha hx

end SSA.RAOpenRuns
