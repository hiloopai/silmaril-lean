module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Litmus.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Loop
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Realize
import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Thms

/-! # The same mixed observation on both weak machines -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86 V2.X86.Bridge RA.Simulation
open BulkWeak.Litmus

private theorem sc_write (t : Bool) (a : Nat) (h : Mem) (lt : a < 2^64) :
    Write Control.sc t a 1 h (Bulk.put h a (some 1)) := by
  let req : MemRequest 1 0 64 Unit X86AccessDescriptor := ⟨writeAcc, BitVec.ofNat 64 a, ()⟩
  let data : Fin 1 → UInt8 := fun _ => 1
  have addr : req.address.toNat = a := Nat.mod_eq_of_lt lt
  have bytes : dataToBytes 1 data = [1] := by decide
  refine ⟨?_, rfl, rfl, ?_⟩
  · have obs := Control.Observes.store (t := t) 1 req rfl data Fin.elim0
    rwa [addr, bytes] at obs
  · change _ = writeMem h req.address.toNat (dataToBytes 1 data)
    rw [addr, bytes, single_write]

theorem tso_mixed : exposed Control.tso (xembed zero) (xembed done) := by
  let m := Bulk.put zero 1 (some 1)
  have rd : mixed Control.sc m m := by
    let req : MemRequest 2 0 64 Unit X86AccessDescriptor := ⟨readAcc, 1, ()⟩
    let reply : ReadResult 2 0 := ⟨fun i => if i.val = 0 then 1 else 0, Fin.elim0⟩
    have bytes : readResultToBytes 2 reply = [1,0] := by decide
    refine ⟨?_, rfl, rfl, ?_⟩
    · have obs := Control.Observes.load (t := true) 2 req rfl reply
      rwa [bytes] at obs
    · change readMem m 1 2 = some (readResultToBytes 2 reply)
      rw [bytes]
      rfl
  have endpoint : Bulk.put m 2 (some 1) = done :=
    Bulk.walk_eq (.constant (some 1)) 1 0 2 zero
  rw [← endpoint]
  exact ⟨_, _, embed (sc_write false 1 zero (by decide)), embed rd, embed (sc_write false 2 m (by decide))⟩

theorem ra_mixed : ∃ u, exposed RA.handler (RA.initial zero) u ∧ RA.finalMem u = done := by
  obtain ⟨a, b, first, peer, last⟩ := tso_mixed
  have tail : Move a (xembed done) (fun x y => ∃ z, mixed RA.handler x z ∧ Write RA.handler false 2 1 z y) :=
    compose (action peer) (action last) (fun _ z _ r w => ⟨z, r, w⟩)
  have sim : Move (xembed zero) (xembed done) (exposed RA.handler) :=
    compose (action first) tail (by rintro _ x _ w ⟨y, r, v⟩; exact ⟨x, y, w, r, v⟩)
  obtain ⟨k, back⟩ := sim 0
  have fit := empty_fit (s := xembed (Tid := Bool) done) (fun _ => rfl) k
  obtain ⟨_, start, fwd⟩ := back _ fit
  obtain ⟨r, _, matched, _, steps⟩ := fwd _ _ (initial_match start)
  exact ⟨r, steps, drained_match fit matched (fun _ => rfl)⟩

theorem exposed_run {S : Type} {H : Handler Bool S} {env : S → S → Prop} {s u : S}
    (h : exposed H s u) : Run H (Gap H env (fun _ => False) false) false fill s u := by
  obtain ⟨a, b, first, peer, last⟩ := h
  have gap : Gap H env (fun _ => False) false a b :=
    .single (.inr ⟨true, _, _, .load true 1 [1,0], by decide, fun _ hx => hx.elim, peer⟩)
  refine ⟨u, ⟨a, ⟨s, rfl, ?_⟩, ?_⟩, .refl⟩
  · exact ⟨s, 1, s, s, .refl, ⟨rfl, rfl⟩, .refl, first⟩
  · exact ⟨b, 1, b, b, gap, ⟨rfl, rfl⟩, .refl, last⟩

theorem tso_framed : TsoRun (RA.InSpan 1 2) false fill (xembed zero) (xembed framed) := by
  let a := Bulk.put zero 1 (some 1)
  let b := Bulk.put a 3 (some 1)
  have away : Away (RA.InSpan 1 2) (.store true 3 [1]) := by
    intro x hx hit
    unfold RA.InSpan at hx hit
    omega
  have gap : Gap Control.tso XFlush (RA.InSpan 1 2) false (xembed a) (xembed b) :=
    .single (.inr ⟨true, _, _, _, by decide, away, embed (sc_write true 3 a (by decide))⟩)
  refine ⟨_, ⟨xembed a, ⟨xembed zero, rfl, ?_⟩, ?_⟩, .refl⟩
  · exact ⟨_, 1, _, _, .refl, ⟨rfl, rfl⟩, .refl, embed (sc_write false 1 zero (by decide))⟩
  · exact ⟨_, 1, _, _, gap, ⟨rfl, rfl⟩, .refl, embed (sc_write false 2 b (by decide))⟩

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs
