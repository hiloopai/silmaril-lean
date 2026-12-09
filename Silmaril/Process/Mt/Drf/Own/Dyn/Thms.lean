module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Defs
public import Silmaril.Process.Mt.Drf.Own.Thms
import Silmaril.Proofs.Process.Mt.Drf.Own.Dyn

/-!
# DRF transfer with dynamic ownership: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Own/Dyn.lean`), for every
user ISA `U`, primitive table `P`, base relation `base`, start `C0` and configuration-dependent
ownership `own` with `DDisc U P base C0 own`:

* **`step_match_dyn`**: `DAbs own` is a backward simulation of `MtStep U tso`
  by `MtStep U sc` from SC-reachable configurations: a flush is matched by no SC step, every other
  step by exactly one. Ownership may move between threads at any SC step, as long as it leaves a
  thread only at that thread's synchronising steps (`DDisc.keep`, `DDisc.plain`); the moved
  bytes are then not in the old owner's buffer, which a synchronising step needs drained;
* **`reach_match_dyn`**, **`drfSc_dyn`**: every drained TSO configuration reachable from
  `C0.toTso` is SC-reachable from `C0` (endpoint recovery);
* `obs_recover_dyn`: drained observations are SC observations;
* `fault_match_dyn`, `tso_safe_dyn`, `reflects_dyn`: synchronised faults (`SyncFault`) are
  reflected; full TSO faults of undrained callers are not claimed (as in `Drf/Own`);
* `disc_dyn`: `Drf/Own`'s static fragment is the constant case.

Toward the general reordering proof (structural facts of `tso`, no ISA hypotheses):
`view_flushAt_self`, `view_flushAt_other`, `view_flushAt_regions`, `flushAt_comm`,
`append_flushAt_comm`.

Nothing is claimed about progress. `Drf/Own/Dyn/Example` runs an actual two-thread transfer.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own

open Silmaril.Process.Mt

variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 : MtCfg U.St γ sc.S}
  {own : MtCfg U.St γ sc.S → Owner}

/-- The start: an SC configuration stands for itself with empty buffers. -/
theorem dabs_init (C : MtCfg U.St γ sc.S) : DAbs own C C.toTso :=
  Silmaril.Proofs.Process.Mt.Own.dabs_init C

/-- **Backward simulation, one step**, with dynamic ownership. -/
theorem step_match_dyn (H : DDisc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c c' : MtCfg U.St γ tso.S} (hR : DAbs own A c)
    (hs : MtStep U tso P base c c') :
    ∃ A', DAbs own A' c' ∧ ((IsFlush c c' ∧ A' = A) ∨ MtStep U sc P base A A') :=
  Silmaril.Proofs.Process.Mt.Own.step_match_dyn H hA hR hs

/-- **Backward simulation, runs.** -/
theorem reach_match_dyn (H : DDisc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ∃ A, MtReach U sc P base C0 A ∧ DAbs own A c :=
  Silmaril.Proofs.Process.Mt.Own.reach_match_dyn H h

/-- **Drained endpoints are SC-reachable** (`Task.drfSc`'s conclusion) for the dynamically
owned fragment. -/
theorem drfSc_dyn (H : DDisc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) (hd : c.Drained) : MtReach U sc P base C0 c.ofTso :=
  let ⟨_, hA, hR⟩ := reach_match_dyn H h; abs_drained hR.1 hd ▸ hA

/-- **Observations transfer** on drained configurations. -/
theorem obs_recover_dyn (H : DDisc U P base C0 own) {Q : Option Nat × Sh γ → Prop}
    (hQ : ∀ A, MtReach U sc P base C0 A → Q (A.obs sc)) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) (hd : c.Drained) : Q (c.obs tso) :=
  let ⟨A, hA, hR⟩ := reach_match_dyn H h; obs_drained hR.1 hd ▸ hQ A hA

/-- **Synchronised faults transfer.** -/
theorem fault_match_dyn (H : DDisc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c : MtCfg U.St γ tso.S} (hR : DAbs own A c)
    (hf : SyncFault U P c) : MtFault U sc P A :=
  Silmaril.Proofs.Process.Mt.Own.fault_match_dyn H hA hR hf

/-- `DAbs`, restricted to SC-reachable configurations, satisfies `Refine`'s reflection
hypotheses (with synchronised TSO faults). -/
theorem reflects_dyn (H : DDisc U P base C0 own) :
    Reflects (MtStep U sc P base) (MtFault U sc P) (MtStep U tso P base) (SyncFault U P)
      (fun A c => MtReach U sc P base C0 A ∧ DAbs own A c) :=
  Silmaril.Proofs.Process.Mt.Own.reflects_dyn H

/-- **Safety reflects** from SC to TSO. -/
theorem tso_safe_dyn (H : DDisc U P base C0 own)
    (hsafe : ∀ A, MtReach U sc P base C0 A → ¬ MtFault U sc P A) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ¬ SyncFault U P c :=
  safe_reflect (reflects_dyn H) ⟨.refl, dabs_init C0⟩ hsafe h

/-- The static fragment is the constant case. -/
theorem disc_dyn {o : Owner} (H : Disc U P base C0 o) : DDisc U P base C0 (fun _ => o) :=
  Silmaril.Proofs.Process.Mt.Own.disc_dyn H

/-! ## Commutation of TSO memory steps -/

section
variable {s : TsoS} {t u w : Nat} {e e' : BufEntry} {L L' W : List BufEntry}

theorem silent_flushAt (h : s.buf t = e :: L) : tso.silent s (flushAt s t e L) :=
  Silmaril.Proofs.Process.Mt.Own.silent_flushAt h

/-- Flushing its own oldest entry does not change a thread's view. -/
theorem view_flushAt_self (h : s.buf t = e :: L) : tso.view (flushAt s t e L) t = tso.view s t :=
  Silmaril.Proofs.Process.Mt.Own.view_flushAt_self h

/-- Flushing another thread's entry changes a view only on that entry's bytes. -/
theorem view_flushAt_other (hut : u ≠ t) {a : Nat} (ha : ¬ EntCovers e a) :
    (tso.view (flushAt s u e L) t).bytes[a]? = (tso.view s t).bytes[a]? :=
  Silmaril.Proofs.Process.Mt.Own.view_flushAt_other hut ha

theorem view_flushAt_regions : (tso.view (flushAt s u e L) t).regions = (tso.view s t).regions :=
  Silmaril.Proofs.Process.Mt.Own.view_flushAt_regions

/-- Flushes of different threads on disjoint bytes commute. -/
theorem flushAt_comm (h : u ≠ w) (hd : ∀ a, EntCovers e a → ¬ EntCovers e' a) :
    flushAt (flushAt s u e L) w e' L' = flushAt (flushAt s w e' L') u e L :=
  Silmaril.Proofs.Process.Mt.Own.flushAt_comm h hd

/-- A flush commutes with another thread's buffered commit. -/
theorem append_flushAt_comm (h : t ≠ u) :
    flushAt { s with buf := upd s.buf t (s.buf t ++ W) } u e L =
      { flushAt s u e L with buf := upd (flushAt s u e L).buf t ((flushAt s u e L).buf t ++ W) } :=
  Silmaril.Proofs.Process.Mt.Own.append_flushAt_comm h

end

end Silmaril.Process.Mt.Own
