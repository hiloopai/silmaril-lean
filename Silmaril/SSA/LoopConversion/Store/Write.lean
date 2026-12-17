module

public import Silmaril.SSA.LoopConversion.Store.Defs

import Silmaril.Proofs.SSA.LoopConversion.Store

/-! The standard machine witnesses the single-outcome store premises. -/

public section
namespace SSA.LoopConversion.Store

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {l : A} {w r : Heap A} {v : Val A} {s : Finset A} {x z : X} {value : X → Val A} {next : X → Y ⊕ X}

/-- SC assumptions of the bridge on the standard heap. -/
theorem bridge : Bridge (model A).Mt (thr A).sem :=
  Proofs.bridge (A := A)

/-- An owned write preserves the domain of the heap. -/
theorem write_stable (l : A) (v : Val A) : StableAct (model A).Mt (writeA l v) :=
  Proofs.write_stable l v

/-- Writing a renamed value at a renamed address. -/
theorem smul_write (π : FinPerm A) (l : A) (v : Val A) (x : X) :
    π • write l v x = write (π l) (π • v) (π • x) :=
  Proofs.smul_write π l v x

/-- Exact value and heap after a write. -/
theorem write_exit (hl : l ∈ w.dom) :
    (model A).Mt.Exits (write l v x) w ∅ z r ↔ z = x ∧ r = w.set l v :=
  Proofs.write_exit hl

/-- Exclusive ownership excludes every fault. -/
theorem write_confined (hl : l ∈ w.dom) : Confined (model A).Mt (write l v x) w :=
  Proofs.write_confined hl

/-- A write with a returning continuation cannot diverge. -/
theorem write_ends : ¬ (model A).Mt.Diverges (write l v x) w :=
  Proofs.write_ends

/-- An owned write has exactly one outcome. -/
theorem write_one (hl : l ∈ w.dom) : (model A).Mt.OneOut (write l v x) w :=
  Proofs.write_one hl

end SSA.LoopConversion.Store
