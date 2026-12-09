module

public import Silmaril.Machine.BPF.Translation.Defs
import Silmaril.Machine.BPF.ISA.Thms
import Silmaril.Machine.BPF.Classic.Thms
import Silmaril.Proofs.Machine.BPF.Translation.Correctness

public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation
open ISA.Extended

variable {H K σ : Type}

theorem compile_correct {p : List ISA.Classic.Insn} {q : List (Insn H K)}
    (compiled : compile p = some q) (e : Classic.Env) (profile : PacketProfile p e)
    (cfg : Extended.Config) (driver : Extended.Driver H K σ) (w : Extended.World σ)
    (fuel : Nat) (enough : budget p.length ≤ fuel) :
    ∃ h, Classic.eval p.toArray e = .halt h ∧
      (Extended.run cfg q driver fuel (entry e w)).reason? = some (.exit (h.value.setWidth 64)) := by
  simp [compile, accepts, -List.all_eq_true] at compiled
  obtain ⟨⟨verified, supported⟩, rfl⟩ := compiled
  obtain ⟨table, checked, _⟩ := Classic.verify_ready verified
  have size := (Classic.analyze_size checked).2.1
  obtain ⟨v, run, eval⟩ := Classic.verify_sound verified e
  simp only [List.size_toArray] at size run
  exact ⟨v, eval, emit_correct size supported profile run cfg driver w fuel enough⟩

theorem lower_valid (pr : Profile) (f : Features) (d : Nat → Nat) (i : ISA.Classic.Insn)
    (h : usesPacket i → f.packet) :
    (lower d i).all (fun j => wellFormed pr f (.core j)) := by
  have reg (r) : validReg (register r) := by cases r <;> decide
  have arg (s) : (operand s).valid := by cases s <;> rfl
  cases i <;> simp [usesPacket] at h <;>
    simp [lower, mov, wellFormed, valid, Core.valid, Insn.enabled, Core.enabled, reg, arg, h]
  all_goals try split
  all_goals simp [Source.valid, validReg] at reg arg ⊢ <;> simp [reg, arg]

theorem emit_wellFormed (p : List ISA.Classic.Insn) (pr : Profile) (f : Features)
    (hf : p.any usesPacket → f.packet) :
    (emit p).all (wellFormed pr f) := by
  have body : (blocks p).flatten.all (fun j => wellFormed pr f (.core j)) := by
    induction p with
    | nil => simp [blocks]
    | cons i is ih =>
      have h := lower_valid pr f (span (blocks is)) i (fun hi => hf (by simp [hi]))
      have tail := ih (fun ht => hf (by simp [ht]))
      simp [blocks, h, tail]
  simpa [emit, prologue, Function.comp_def, mov, wellFormed, valid, Core.valid, Insn.enabled,
    Core.enabled, Source.valid, validReg] using body

private theorem classic_raw (p : List ISA.Classic.Insn) :
    (p.map ISA.Classic.encode).mapM ISA.Classic.decode = some p := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    simp [List.mapM_cons, (ISA.Classic.decode_iff _ i).mpr rfl, ih]

theorem compileRaw_commutes (p : List ISA.Classic.Insn) (pr : Profile) :
    (compileRaw (p.map ISA.Classic.encode)).bind (decodeProgram pr (features p)) = compile p := by
  have wf := emit_wellFormed p pr (features p) id
  have inv := (decodeProgram_iff pr (features p) _ _).mpr ⟨wf, rfl⟩
  rw [compileRaw, classic_raw]
  by_cases ok : accepts p <;> simp [compile, ok, inv]

theorem compileBytes_commutes (src dst : ISA.Endian) (p : List ISA.Classic.Insn) (pr : Profile) :
    (compileBytes src dst (ISA.Classic.toBytes src p)).bind (fromBytes dst pr (features p)) =
      compile p := by
  have input := (ISA.Classic.fromBytes_iff src _ p).mpr rfl
  have wf := emit_wellFormed p pr (features p) id
  have inv := (fromBytes_iff dst pr (features p) _ _).mpr ⟨wf, rfl⟩
  by_cases ok : accepts p <;> simp [compileBytes, input, compile, ok, inv]

theorem compileBytes_spec {src dst : ISA.Endian} {bs out : List ISA.Byte}
    (pr : Profile) (h : compileBytes src dst bs = some out) :
    ∃ p q, ISA.Classic.fromBytes src bs = some p ∧ compile p = some q ∧
      fromBytes dst pr (features p) out = some q := by
  unfold compileBytes at h
  cases hi : ISA.Classic.fromBytes src bs with
  | none => simp [hi] at h
  | some p =>
    cases hc : compile (H := ISA.Imm) (K := KfuncId) p with
    | none => simp [hi, hc] at h
    | some q =>
      have diagram := compileBytes_commutes src dst p pr
      rw [(ISA.Classic.fromBytes_iff src bs p).mp hi, compileBytes, h, hc] at diagram
      exact ⟨p, q, rfl, hc, diagram⟩

theorem loose_bytes (src : ISA.Endian) (p : List ISA.Classic.Insn) :
    Classic.decodeBytes src (ISA.Classic.toBytes src p) = some p.toArray := by
  have h : (p.map (fun i => (ISA.Classic.encode i).pack src)).mapM
      (fun s => ISA.Classic.decodeLoose (ISA.Classic.Raw.unpack src s)) = some p := by
    induction p with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.mapM_cons, ISA.Classic.Raw.unpack_pack,
        ISA.Classic.decodeLoose_encode, ih]
      rfl
  simp [Classic.decodeBytes, ISA.Classic.toBytes, ISA.Wire.read_write, -List.mapM_map, h]

theorem runBytes_correct {src : ISA.Endian} {bs out : List ISA.Byte}
    (cfg : Extended.Config) (pr : Profile) (hb : compileBytes src cfg.host bs = some out) :
    ∃ p : List ISA.Classic.Insn, Classic.checkBytes src bs = some p.toArray ∧
      ∀ (e : Classic.Env), PacketProfile p e →
      ∀ (driver : Extended.Driver ISA.Imm ISA.Extended.KfuncId σ)
        (w : Extended.World σ) (fuel : Nat), budget p.length ≤ fuel →
        ∃ h, Classic.eval p.toArray e = .halt h ∧
          (Extended.runBytes cfg pr (features p) out driver fuel (entry e w)).reason? =
            some (.exit (h.value.setWidth 64)) := by
  obtain ⟨p, q, hin, hq, hout⟩ := compileBytes_spec pr hb
  refine ⟨p, Classic.checkBytes_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← (ISA.Classic.fromBytes_iff _ _ _).mp hin, loose_bytes]
  · simp [compile, accepts] at hq
    exact hq.1.1
  · intro e hp driver w fuel enough
    rw [Extended.runBytes, hout]
    exact compile_correct hq e hp cfg driver w fuel enough

end Silmaril.Proofs.Machine.BPF.Translation
