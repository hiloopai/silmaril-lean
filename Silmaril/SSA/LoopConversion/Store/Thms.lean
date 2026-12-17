module

public import Silmaril.SSA.LoopConversion.Store.Write

import Silmaril.Proofs.SSA.LoopConversion.Delay

/-! Delaying writes preserves all five observations, even for unbounded feedback. -/

public section
namespace SSA.LoopConversion.Store

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {l : A} {w r : Heap A} {v : Val A} {s : Finset A} {x z : X} {value : X → Val A} {next : X → Y ⊕ X}

variable (hl : l ∈ s) (hv : FunSupports (↑s : Set A) value)
  (hn : FunSupports (↑s : Set A) next)

include hl hv in
/-- The conversion restores the value-indexed cell invariant. -/
theorem converter :
    Conversion (model A).Mt s (fun _ w => l ∈ w.dom)
      (fun x w => w.val l = some (value x)) (flush l value) :=
  Proofs.converter hl hv

include hl hv hn

/-- Only membership in the owned domain is required by the deferred loop. -/
theorem deferred_body :
    Body (model A).Mt s (fun _ w => l ∈ w.dom) (deferred l value next) :=
  Proofs.deferred_body hl hv hn

/-- The eager loop maintains the stored value at each entry. -/
theorem eager_body :
    Body (model A).Mt s (fun x w => w.val l = some (value x)) (eager l value next) :=
  Proofs.eager_body hl hv hn

/-- The one-round pool equation follows from the overwrite law for the heap. -/
theorem square (h : l ∈ w.dom) :
    Pool.EquivRet (model A).Mt (thr A).sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.bind (deferred l value next x) (hat (flush l value))))
      (Tree.thrF (Tree.bind (flush l value x) (eager l value next))) (w, emp) :=
  Proofs.square hl hv hn h

/-- A final write replaces the initial write and all backedge writes. There is no termination hypothesis. -/
theorem delay (h : l ∈ w.dom) :
    Pool.EquivRet (model A).Mt (thr A).sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.dagger (deferred l value next) x))
      (Tree.thrF (Tree.bind (flush l value x) (Tree.dagger (eager l value next)))) (w, emp) :=
  Proofs.delay hl hv hn h

end SSA.LoopConversion.Store
