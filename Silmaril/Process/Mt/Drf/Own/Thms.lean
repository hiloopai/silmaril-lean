module

public import Silmaril.Process.Mt.Drf.Own.Defs
public import Silmaril.Process.Mt.Refine.Thms
public import Silmaril.Process.Mt.Csl.Proc.Thms
import Silmaril.Proofs.Process.Mt.Drf.Own

/-!
# DRF transfer for the privately buffered fragment: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Own.lean`), for every user
ISA `U`, primitive table `P`, base relation `base`, start `C0` and ownership `own` with
`Disc U P base C0 own`:

* **`step_match`**: the boundary relation `Abs own` (pending writes installed) is a backward
  simulation of `MtStep U tso` by `MtStep U sc`, from SC-reachable configurations: a flush is
  matched by no SC step (same `A`), every other step by exactly one;
* **`reach_match`**: every configuration TSO reaches from `C0.toTso` stands, under `Abs`, for a
  configuration SC reaches from `C0`;
* **`drfSc_own`**: the conclusion of `Drf/Proc`'s `Task.drfSc` for this fragment: every drained
  TSO configuration reachable from `C0.toTso` is SC-reachable from `C0`;
* `obs_drained`, `obs_recover`: observations of drained TSO configurations are SC observations;
* **`fault_match`**, `tso_safe`: synchronised TSO faults (`SyncFault`) come from SC faults, so
  a process safe under SC has none under TSO;
* **`reflects`**: the same facts packaged as `Refine`'s `Reflects` (with `SyncFault`), so
  `safe_reflect` applies; `Refine`'s forward arrow `scTso` gives the other direction
  (`tso_safe_sc`);
* **`mt_adequacy_tso_own`**: `Csl/Proc`'s thread-modular adequacy carried to x86-TSO for the
  fragment, without `Csl/Proc`'s open `Task.tsoSound`: no synchronised TSO fault, and every
  reachable TSO configuration stands for a `Good` configuration.

`Drf/Own/Example` shows the fragment is not vacuous: a two-thread process whose stores stay in
a store buffer while the other thread runs, where `Reflects` along `Refine`'s `scTso` fails
and `Abs` holds.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own

open Silmaril.Process.Mt

variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 : MtCfg U.St γ sc.S}
  {own : Owner}

/-- The start: an SC configuration stands for itself with empty buffers. -/
theorem abs_init (C : MtCfg U.St γ sc.S) : Abs own C C.toTso :=
  Silmaril.Proofs.Process.Mt.Own.abs_init C

/-- **Backward simulation, one step.** From an SC-reachable `A` standing for `c`, a TSO step
`c → c'` is matched by no SC step if it is a flush, and by one SC step otherwise. -/
theorem step_match (H : Disc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c c' : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hs : MtStep U tso P base c c') :
    ∃ A', Abs own A' c' ∧ ((IsFlush c c' ∧ A' = A) ∨ MtStep U sc P base A A') :=
  Silmaril.Proofs.Process.Mt.Own.step_match H hA hR hs

/-- **Backward simulation, runs.** -/
theorem reach_match (H : Disc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ∃ A, MtReach U sc P base C0 A ∧ Abs own A c :=
  Silmaril.Proofs.Process.Mt.Own.reach_match H h

/-- A drained configuration stands only for itself. -/
theorem abs_drained {A : MtCfg U.St γ sc.S} {c : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hd : c.Drained) : A = c.ofTso :=
  Silmaril.Proofs.Process.Mt.Own.abs_drained hR hd

/-- **`Task.drfSc`'s conclusion for the privately buffered fragment.** -/
theorem drfSc_own (H : Disc U P base C0 own) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) (hd : c.Drained) : MtReach U sc P base C0 c.ofTso :=
  let ⟨_, hA, hR⟩ := reach_match H h; abs_drained hR hd ▸ hA

/-- Drained configurations show the same observation as the configuration they stand for. -/
theorem obs_drained {A : MtCfg U.St γ sc.S} {c : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hd : c.Drained) : A.obs sc = c.obs tso := by rw [abs_drained hR hd]; rfl

/-- **Observations transfer**: a property of the observation of every SC-reachable
configuration holds of every drained TSO-reachable one. -/
theorem obs_recover (H : Disc U P base C0 own) {Q : Option Nat × Sh γ → Prop}
    (hQ : ∀ A, MtReach U sc P base C0 A → Q (A.obs sc)) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) (hd : c.Drained) : Q (c.obs tso) :=
  let ⟨A, hA, hR⟩ := reach_match H h; obs_drained hR hd ▸ hQ A hA

/-- **Faults transfer**: a synchronised TSO fault stands for an SC fault. -/
theorem fault_match (H : Disc U P base C0 own) {A : MtCfg U.St γ sc.S}
    (hA : MtReach U sc P base C0 A) {c : MtCfg U.St γ tso.S} (hR : Abs own A c)
    (hf : SyncFault U P c) : MtFault U sc P A :=
  Silmaril.Proofs.Process.Mt.Own.fault_match H hA hR hf

/-- `Abs`, restricted to SC-reachable configurations, satisfies `Refine`'s reflection
hypotheses (with synchronised TSO faults). -/
theorem reflects (H : Disc U P base C0 own) :
    Reflects (MtStep U sc P base) (MtFault U sc P) (MtStep U tso P base) (SyncFault U P)
      (fun A c => MtReach U sc P base C0 A ∧ Abs own A c) :=
  Silmaril.Proofs.Process.Mt.Own.reflects H

/-- **Safety reflects** from SC to TSO through `Refine.safe_reflect`. -/
theorem tso_safe (H : Disc U P base C0 own)
    (hsafe : ∀ A, MtReach U sc P base C0 A → ¬ MtFault U sc P A) {c : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base C0.toTso c) : ¬ SyncFault U P c :=
  safe_reflect (reflects H) ⟨.refl, abs_init C0⟩ hsafe h

/-- A synchronised fault is a fault. -/
theorem SyncFault.mtFault {c : MtCfg U.St γ tso.S} (h : SyncFault U P c) : MtFault U tso P c :=
  let ⟨hl, t, r, s, ht, hr, hk⟩ := h
  ⟨hl, t, r, s, ht, hr, hk.imp id fun ⟨_, hp⟩ => hp⟩

/-- On drained configurations every fault is synchronised. -/
theorem SyncFault.of_drained {c : MtCfg U.St γ tso.S} (h : MtFault U tso P c) (hd : c.Drained) :
    SyncFault U P c :=
  let ⟨hl, t, r, s, ht, hr, hk⟩ := h
  ⟨hl, t, r, s, ht, hr, hk.imp id fun hp => ⟨hd t, hp⟩⟩

open Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc in
/-- **Thread-modular adequacy under x86-TSO, for the privately buffered fragment** (no
`Task.tsoSound`): from a start satisfying `Csl/Proc`'s compatibility conditions, every TSO
configuration reachable from it has no synchronised fault and stands for a `Good`
configuration. -/
theorem mt_adequacy_tso_own (H : Disc U P base C0 own)
    {I : HProp Loc (Val γ)} {Q : Nat → TRec U.St → Heap Loc (Val γ) → Prop}
    {hs : Nat → Heap Loc (Val γ)} {hI : Heap Loc (Val γ)}
    (g : GInv (procT U P base) I Q (enc P base C0) hs hI) {c : MtCfg U.St γ tso.S}
    (r : MtReach U tso P base C0.toTso c) :
    ¬ SyncFault U P c ∧ ∃ A, Abs own A c ∧ Good (procT U P base) I Q (enc P base A) :=
  let ⟨A, hA, hR⟩ := reach_match H r; let ⟨hn, hg⟩ := mt_adequacy g hA
  ⟨fun hf => hn (fault_match H hA hR hf), A, hR, hg⟩

end Silmaril.Process.Mt.Own
