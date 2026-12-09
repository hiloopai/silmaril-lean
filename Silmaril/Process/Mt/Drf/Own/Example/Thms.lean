module

public import Silmaril.Process.Mt.Drf.Own.Example.Defs
public import Silmaril.Process.Mt.Drf.Own.Thms
import Silmaril.Proofs.Process.Mt.Drf.Own.Example

/-!
# A privately buffered process: what is proved

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Own/Example.lean`):

* `exDisc`: the two-thread toy process satisfies the fragment's hypotheses `Disc`;
* `ex_pending`: a TSO run reaches a configuration in which thread `2` has passed its
  synchronising `gettid` while thread `1`'s store is still in its buffer;
* **`ex_not_reflects_scTso`**: `Refine`'s reflection hypotheses fail along `scTso` (empty
  buffers) for this process, already after thread `1`'s first buffered store;
* **`ex_abs`**: `Drf/Own`'s boundary relation does relate that intermediate configuration to an
  SC-reachable one, in which thread `2` has also passed `gettid`;
* `ex_drfSc`: every drained TSO configuration of the process is SC-reachable.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own.Example

open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own

theorem exDisc : Disc ex exP (Base.none Unit) exC0 exOwn :=
  Silmaril.Proofs.Process.Mt.Own.Example.exDisc

theorem ex_pending : ∃ c, MtReach ex tso exP (Base.none Unit) exC0.toTso c ∧ c.ms.buf 1 ≠ [] ∧
    ∃ r, c.th 2 = some r ∧ r.st = .run (2 : Nat) :=
  Silmaril.Proofs.Process.Mt.Own.Example.ex_pending

/-- **Reflection along `scTso` fails**, for a process in the fragment. -/
theorem ex_not_reflects_scTso :
    ¬ Reflects (MtStep ex sc exP (Base.none Unit)) (MtFault ex sc exP)
      (MtStep ex tso exP (Base.none Unit)) (MtFault ex tso exP) (CfgRel (UIsa.Hom.id ex) scTso) :=
  fun h => let ⟨_, hs, hb⟩ := Silmaril.Proofs.Process.Mt.Own.Example.ex_step1
    let ⟨_, _, hR⟩ := h.step (cfgRel_scTso exC0) hs; hb (hR.2.1.2 1)

/-- **The boundary relation holds where `scTso` does not.** -/
theorem ex_abs : ∃ c A, MtReach ex tso exP (Base.none Unit) exC0.toTso c ∧ c.ms.buf 1 ≠ [] ∧
    MtReach ex sc exP (Base.none Unit) exC0 A ∧ Abs exOwn A c ∧
      ∃ r, A.th 2 = some r ∧ r.st = .run (2 : Nat) :=
  let ⟨c, hc, hb, r, hr, hs⟩ := ex_pending; let ⟨A, hA, hR⟩ := reach_match exDisc hc
  ⟨c, A, hc, hb, hA, hR, r, hR.1 ▸ hr, hs⟩

theorem ex_drfSc {c : MtCfg ex.St Unit tso.S} (h : MtReach ex tso exP (Base.none Unit) exC0.toTso c)
    (hd : c.Drained) : MtReach ex sc exP (Base.none Unit) exC0 c.ofTso :=
  drfSc_own exDisc h hd

end Silmaril.Process.Mt.Own.Example
