module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Example.Defs
public import Silmaril.Process.Mt.Drf.Own.Dyn.Thms
import Silmaril.Proofs.Process.Mt.Drf.Own.Dyn.Example

/-!
# Ownership transfer through a release and an acquire: what is proved

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Own/Dyn/Example.lean`):

* `trDDisc`: the two-thread transfer process is in the dynamically owned fragment;
* **`tr_not_static`**: it is in no static fragment (`Disc`), for any ownership: both threads
  store to byte `10`;
* **`tr_owned_before`**: a TSO run reaches a configuration where thread `1`'s store to byte `10`
  is pending, and `DAbs` relates it to an SC-reachable configuration in which thread `1` owns
  byte `10`;
* **`tr_owned_after`**: continuing that run, thread `1`'s buffer has drained, it has released,
  thread `2` has acquired and its store to byte `10` is pending; `DAbs` relates this to an
  SC-reachable configuration in which byte `10` is thread `2`'s and no longer thread `1`'s
  (the owned-buffer invariant `AbsMem.owned`, across the transfer);
* **`tr_endpoint`**: the run drains with byte `10` holding thread `2`'s value, and that drained
  endpoint is SC-reachable (`drfSc_dyn`); `tr_drfSc`: every drained TSO endpoint is.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own.Dyn.Example

open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own

theorem trDDisc : DDisc tr trP (Base.none Unit) trC0 trOwn :=
  Silmaril.Proofs.Process.Mt.Own.Dyn.Example.trDDisc

/-- **No static ownership** puts the process in `Drf/Own`'s fragment. -/
theorem tr_not_static : ¬ ∃ o : Owner, Disc tr trP (Base.none Unit) trC0 o :=
  Silmaril.Proofs.Process.Mt.Own.Dyn.Example.tr_not_static

/-- Before the transfer: thread `1`'s store is pending, and it owns the byte. -/
theorem tr_owned_before : ∃ c A, MtReach tr tso trP (Base.none Unit) trC0.toTso c ∧
    c.ms.buf 1 ≠ [] ∧ MtReach tr sc trP (Base.none Unit) trC0 A ∧ DAbs trOwn A c ∧
      trOwn A 1 10 :=
  let ⟨c1, _, _, h1, hb1, ht1, _⟩ := Silmaril.Proofs.Process.Mt.Own.Dyn.Example.tr_run
  let ⟨A, hA, hR⟩ := reach_match_dyn trDDisc h1
  ⟨c1, A, h1, hb1, hA, hR, rfl,
    .inl ⟨rfl, fun h => by unfold Released at h; rw [← hR.1.1, ht1] at h; cases h⟩⟩

/-- **After the transfer**: thread `1` has drained and released, thread `2`'s store to the same
byte is pending, and the byte is thread `2`'s. -/
theorem tr_owned_after : ∃ c A, MtReach tr tso trP (Base.none Unit) trC0.toTso c ∧
    c.ms.buf 1 = [] ∧ c.ms.buf 2 ≠ [] ∧ c.th 1 = some { st := .run (2 : Nat) } ∧
    MtReach tr sc trP (Base.none Unit) trC0 A ∧ DAbs trOwn A c ∧ trOwn A 2 10 ∧ ¬ trOwn A 1 10 :=
  let ⟨_, c5, _, h1, _, _, h5, hb1, hb2, ht1, _⟩ :=
    Silmaril.Proofs.Process.Mt.Own.Dyn.Example.tr_run
  let ⟨A, hA, hR⟩ := reach_match_dyn trDDisc (h1.trans h5)
  have hrel : Released A := (hR.1.1 ▸ ht1 : A.th 1 = _)
  ⟨c5, A, h1.trans h5, hb1, hb2, ht1, hA, hR, ⟨rfl, .inr ⟨rfl, hrel⟩⟩,
    fun ⟨_, h⟩ => h.elim (fun h => h.2 hrel) (fun h => absurd h.1 (by decide))⟩

/-- **The drained endpoint is recovered**: the run drains with thread `2`'s value in byte `10`,
and SC reaches that configuration. -/
theorem tr_endpoint : ∃ c, MtReach tr tso trP (Base.none Unit) trC0.toTso c ∧ c.Drained ∧
    c.ms.mem.bytes[10]? = some 2 ∧ MtReach tr sc trP (Base.none Unit) trC0 c.ofTso :=
  let ⟨_, _, c6, h1, _, _, h5, _, _, _, _, h6, hd, hv, _⟩ :=
    Silmaril.Proofs.Process.Mt.Own.Dyn.Example.tr_run
  ⟨c6, (h1.trans h5).trans h6, hd, hv, drfSc_dyn trDDisc ((h1.trans h5).trans h6) hd⟩

theorem tr_drfSc {c : MtCfg tr.St Unit tso.S}
    (h : MtReach tr tso trP (Base.none Unit) trC0.toTso c) (hd : c.Drained) :
    MtReach tr sc trP (Base.none Unit) trC0 c.ofTso :=
  drfSc_dyn trDDisc h hd

end Silmaril.Process.Mt.Own.Dyn.Example
