module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Fuel
public import Silmaril.Machine.Ghidra.Varint.Short.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity.Programs
import Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity.Mix
import Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity.Frame
import Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity.Fuel

public section

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity

open Codec (State Layout)
open Short (Call)

variable {d post : Domain} {p q p' q' : Program Call} {s t : State} {l : Layout}

/-! ## Concrete translation -/

theorem pcode_exact : Exact pcode := Proofs.pcode_exact

/-- Both directions matter. Every completed run is specified and every
specified outcome is reachable on this actual input. -/
theorem translated_iff (adm : Admitted p s l) (y : Outcome) :
    translated p s l y ↔ spec p s l y :=
  Proofs.runs_iff pcode_exact p s l adm y

/-- Sufficient fuel at every reached invocation, on *both* sides of each choice. -/
theorem terminates (adm : Admitted p s l) : Terminates p s l :=
  Proofs.terminates p s l adm

theorem translated_nonempty (adm : Admitted p s l) : ∃ y, translated p s l y := by
  obtain ⟨y, hy⟩ := Proofs.spec_nonempty p s l
  exact ⟨y, (translated_iff adm y).mpr hy⟩

/-- Successful finite mixes preserve the event prefix and all backing
outside the short buffer and result spans. -/
theorem translated_frame (adm : Admitted p s l) {ns : List UInt64}
    (h : translated p s l (.ok (ns, t))) : Framed l s t :=
  Proofs.spec_frame p ((translated_iff adm _).mp h)

theorem line_admitted (cs : List Call) :
    Admitted (line cs) s l ↔ Short.InDomain cs s l :=
  Proofs.line_admitted cs s l

theorem line_iff (cs : List Call) (adm : Short.InDomain cs s l) (y : Outcome) :
    translated (line cs) s l y ↔ Short.Execs cs s l y :=
  (translated_iff ((line_admitted cs).mpr adm) y).trans
    ((Proofs.line_spec cs s l y).trans (Short.execs_iff cs s l adm y).symm)

/-- All layouts and backing arrays, even on the paths that fault. -/
theorem mix_admitted (w x : UInt64) (hx : x.toNat < 16384) (s : State) (l : Layout) :
    Admitted (mix w x) s l :=
  Proofs.mix_admitted w x hx s l

theorem mix_success (w x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (hl : l.valid) (hb : Short.backed s l.buffer (Short.width x).toNat)
    (hr : Short.backed s l.result 8) :
    ∃ t, (∀ y, translated (mix w x) s l y ↔ y = .ok ([measured w, measured x, measured x], t)) ∧
      t.events.back? = some ⟨.store, .result, l.result, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? t (l.result + i) = some (x.toNat / 256^i).toUInt8 :=
  Proofs.mix_success w x s l hx hl hb hr

/-! ## Semantic order and composition -/

theorem RefinesOn.refl {Y : Type} (r : Relation Y) : RefinesOn d r r :=
  fun _ _ _ _ h => h

theorem RefinesOn.trans {Y : Type} {a b c : Relation Y}
    (ab : RefinesOn d a b) (bc : RefinesOn d b c) : RefinesOn d a c :=
  fun s l hd y h => bc s l hd y (ab s l hd y h)

/-- Compilation preserves and reflects pointwise behavioral inclusion. -/
theorem refinement_iff (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (translated p) (translated q) ↔ RefinesOn d (spec p) (spec q) :=
  Proofs.refines_iff pcode_exact hp hq

/-- Straight-line programs on the common admitted domain have singleton behaviors. -/
theorem line_order (xs ys : List Call)
    (hx : AdmittedOn d (line xs)) (hy : AdmittedOn d (line ys)) :
    RefinesOn d (translated (line xs)) (translated (line ys)) ↔
      ∀ s l, d s l → Short.callsSpec xs s l = Short.callsSpec ys s l := by
  rw [refinement_iff hx hy]
  simp only [RefinesOn, Proofs.line_spec, forall_eq]

/-- The same counts can accompany different stored words. The converse fails
already with the default layout and caller state. -/
theorem strict_mix (w : UInt64) :
    let a := translated (mix w 128)
    let b := translated (.choice (mix w 128) (mix w 129))
    RefinesOn (fun _ _ => True) a b ∧ ¬ RefinesOn (fun _ _ => True) b a :=
  Proofs.strict_mix w

theorem choice_mono (hp : RefinesOn d (translated p) (translated p'))
    (hq : RefinesOn d (translated q) (translated q')) :
    RefinesOn d (translated (.choice p q)) (translated (.choice p' q')) :=
  fun s l hd y h => h.imp (hp s l hd y) (hq s l hd y)

/-- Only successful prefix states need the suffix comparison. -/
theorem sequence_mono {a b a' b' : Relation Outcome}
    (ha : RefinesOn d a a') (hb : RefinesOn post b b')
    (reach : ∀ s l, d s l → ∀ ns t, a s l (.ok (ns, t)) → post t l) :
    RefinesOn d (sequence a b) (sequence a' b') :=
  Proofs.sequence_mono ha hb reach

/-- Compose two source refinements through the concrete translated calls.
A postcondition for the larger prefix suffices for both programs. -/
theorem compile_seq_mono (hp : AdmittedOn d p) (hp' : AdmittedOn d p')
    (hq : AdmittedOn post q) (hq' : AdmittedOn post q')
    (a : RefinesOn d (spec p) (spec p')) (b : RefinesOn post (spec q) (spec q'))
    (reach : ∀ s l, d s l → ∀ ns t, spec p' s l (.ok (ns, t)) → post t l) :
    RefinesOn d (translated (.seq p q)) (translated (.seq p' q')) :=
  sequence_mono ((refinement_iff hp hp').mpr a) ((refinement_iff hq hq').mpr b)
    (fun s l hd ns t h => reach s l hd ns t (a s l hd _ ((translated_iff (hp s l hd) _).mp h)))

theorem observe_mono {F Y : Type} (view : F → State → Layout → Outcome → Y) (frame : F)
    {a b : Relation Outcome} (h : RefinesOn d a b) :
    RefinesOn d (observe view frame a) (observe view frame b) := by
  rintro s l hd y ⟨v, hv, eq⟩
  exact ⟨v, h s l hd v hv, eq⟩

/-- Exactness also transports refinement defined *at* a common observation. -/
theorem observed_iff {F Y : Type} (view : F → State → Layout → Outcome → Y) (frame : F)
    (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (observe view frame (translated p)) (observe view frame (translated q)) ↔
      RefinesOn d (observe view frame (spec p)) (observe view frame (spec q)) := by
  unfold RefinesOn observe
  refine forall_congr' fun s => forall_congr' fun l => imp_congr_right fun hd => ?_
  simp only [translated_iff (hp s l hd), translated_iff (hq s l hd)]

/-! ## Interface for other interpreters -/

/-- To certify a projected oracle, prove existence and exclude extra
complete replies for every admitted entry. Divergence requires separate treatment. -/
theorem oracle_criterion (oracle : Machine Invocation) :
    Exact oracle ↔ ∀ c s l, c.allowed s l →
      (∃ y, oracle (lower c) s l y) ∧
      (∀ y, oracle (lower c) s l y → pcode (lower c) s l y) :=
  Proofs.oracle_criterion oracle

theorem Exact.runs_iff {m : Machine Invocation} (hm : Exact m)
    (adm : Admitted p s l) (y : Outcome) :
    runs m (compile p) s l y ↔ translated p s l y :=
  (Proofs.runs_iff hm p s l adm y).trans (translated_iff adm y).symm

theorem Exact.refinement_iff {m : Machine Invocation} (hm : Exact m)
    (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (runs m (compile p)) (runs m (compile q)) ↔
      RefinesOn d (translated p) (translated q) :=
  (Proofs.refines_iff hm hp hq).trans (Monotonicity.refinement_iff hp hq).symm

/-! ## Operational fuel order -/

variable {n m : Nat}

theorem scan_prefix {S R : Type} (step : S → Tick S R) (x : S) (le : n ≤ m) :
    (scan step n x).1 <+: (scan step m x).1 :=
  Proofs.scan_prefix step x le

theorem scan_stable {S R : Type} (step : S → Tick S R) (x : S) (le : n ≤ m)
    (done : (scan step n x).2 ≠ none) : scan step m x = scan step n x :=
  Proofs.scan_stable step x le done

theorem length_scan (fuel pc : Nat) (r : Regs) :
    (scan lengthStep fuel (pc, r)).2.getD (.error .exhausted) = execute code fuel pc r :=
  Proofs.length_scan fuel pc r

theorem codec_scan (l : Layout) (fuel pc : Nat) (r : Codec.Regs) (s : State) :
    (scan (codecStep l) fuel (pc, r, s)).2.getD (.error .exhausted) =
      Codec.execute Codec.code l fuel pc r s :=
  Proofs.codec_scan l fuel pc r s

theorem length_stable (pc : Nat) (r : Regs) (le : n ≤ m)
    (done : execute code n pc r ≠ .error .exhausted) :
    execute code m pc r = execute code n pc r :=
  Proofs.length_stable pc r le done

theorem codec_stable (l : Layout) (pc : Nat) (r : Codec.Regs) (s : State)
    (le : n ≤ m) (done : Codec.execute Codec.code l n pc r s ≠ .error .exhausted) :
    Codec.execute Codec.code l m pc r s = Codec.execute Codec.code l n pc r s :=
  Proofs.codec_stable l pc r s le done

/-- Failed admission precedes invocation even with invalid layout or zero fuel. -/
theorem rejected {raw : List Codec.Instr} {fault : Codec.Fault}
    (bad : Codec.decode raw = .error fault) (e : Codec.Entry) (x : UInt64) (fuel : Nat) :
    Codec.invokeChecked raw e l x s fuel = .error fault := by
  unfold Codec.invokeChecked
  rw [bad]
  rfl

theorem checked_stable (e : Codec.Entry) (l : Layout) (x : UInt64) (s : State)
    (le : n ≤ m) (done : Codec.invokeChecked Codec.code e l x s n ≠ .error .exhausted) :
    Codec.invokeChecked Codec.code e l x s m = Codec.invokeChecked Codec.code e l x s n :=
  Proofs.checked_stable e l x s le done

end Silmaril.Machine.Ghidra.Varint.Monotonicity
