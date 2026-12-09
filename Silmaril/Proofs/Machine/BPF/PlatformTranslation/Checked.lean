module

public import Silmaril.Machine.BPF.PlatformTranslation.Defs
import Silmaril.Machine.BPF.Classic.Thms
import Silmaril.Machine.BPF.Extended.Thms
import Silmaril.Machine.BPF.ISA.Thms
import Silmaril.Machine.BPF.Translation.Thms
import Silmaril.Proofs.Machine.BPF.PlatformTranslation.Correctness

public section
namespace Silmaril.Proofs.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.PlatformTranslation
open ISA.Extended
open Silmaril.Machine.BPF.Extended (Config Driver World run)
open Silmaril.Machine.BPF.Translation (entry)
variable {H K H' K' σ : Type}

theorem bindReader_map (reader : H) (q : List Symbolic) (f : H → H') (g : K → K') :
    (bindReader reader q).map (Insn.map f g) = bindReader (f reader) q := by
  simp only [bindReader, List.map_map]
  congr 1
  funext i
  cases i with
  | core _ | helper _ => rfl
  | kfunc k => exact k.elim

theorem compile_correct {p : List ISA.Classic.Insn} {q : List Symbolic}
    (compiled : compile p = some q) (reader : H) (e : Classic.Env) (d : Driver H K σ)
    (hc : HostContract reader e d) (cfg : Config) (w : World σ) (fuel : Nat)
    (enough : budget p.length ≤ fuel) :
    ∃ h, Classic.eval p.toArray e = .halt h ∧
      (run cfg (bindReader reader q) d fuel (entry e w)).reason? =
        some (.exit (h.value.setWidth 64)) := by
  simp [compile] at compiled
  obtain ⟨verified, rfl⟩ := compiled
  rw [run_bindReader reader e d hc]
  exact verify_correct verified e cfg w fuel enough

theorem agrees_with_core {p : List ISA.Classic.Insn} {q : List (Insn H K)}
    (compiled : Translation.compile p = some q) (e : Classic.Env)
    (profile : Translation.PacketProfile p e) (cfg : Config) (d : Driver H K σ) (w : World σ) :
    (run cfg (emit p) (host e) (budget p.length) (entry e w)).reason? =
      (run cfg q d (Translation.budget p.length) (entry e w)).reason? := by
  obtain ⟨v, src, target⟩ := Translation.compile_correct compiled e profile cfg d w _ (Nat.le_refl _)
  simp [Translation.compile, Translation.accepts] at compiled
  obtain ⟨u, src', target'⟩ := verify_correct compiled.1.1 e cfg w _ (Nat.le_refl _)
  cases Classic.Outcome.halt.inj (src.symm.trans src')
  exact target'.trans target.symm

private theorem lower_valid (reader : ISA.Imm) (pr : Profile) (pc : Nat)
    (d : Nat → Nat) (i : ISA.Classic.Insn) :
    (bindReader reader (lower pc d i)).all (wellFormed pr features) := by
  cases hp : Translation.usesPacket i
  · rw [core_lower _ _ _ hp]
    simpa [bindReader, Function.comp_def, Insn.map] using
      Translation.lower_valid pr features d i (by simp [hp])
  · cases i <;> simp [Translation.usesPacket] at hp <;>
      simp [bindReader, lower, Translation.mov, Insn.map, wellFormed, valid, Core.valid,
        Source.valid, validReg, Insn.enabled, Core.enabled, features]

theorem emit_wellFormed (p : List ISA.Classic.Insn) (reader : ISA.Imm) (pr : Profile) :
    (bindReader reader (emit p)).all (wellFormed pr features) := by
  have body (pc : Nat) : (bindReader reader (blocks pc p).flatten).all (wellFormed pr features) := by
    induction p generalizing pc with
    | nil => rfl
    | cons i is ih =>
      simp only [blocks, List.flatten_cons, bindReader, List.map_append, List.all_append,
        Bool.and_eq_true]
      exact ⟨lower_valid reader pr pc _ i, ih _⟩
  simp only [emit, bindReader, List.map_append, List.all_append, Bool.and_eq_true]
  exact ⟨rfl, body 0⟩

theorem compileBytes_commutes (src dst : ISA.Endian) (reader : ISA.Imm)
    (p : List ISA.Classic.Insn) (pr : Profile) :
    (compileBytes src dst reader (ISA.Classic.toBytes src p)).bind (fromBytes dst pr features) =
      (compile p).map (bindReader reader) := by
  have inv := (fromBytes_iff dst pr features _ _).mpr ⟨emit_wellFormed p reader pr, rfl⟩
  by_cases verified : Classic.verify p.toArray <;>
    simp [compileBytes, Classic.checkBytes, Option.filter, Translation.loose_bytes, compile, verified, inv]

theorem runBytes_correct {src : ISA.Endian} {bs out : List ISA.Byte} (cfg : Config)
    (pr : Profile) (reader : ISA.Imm) (hb : compileBytes src cfg.host reader bs = some out) :
    ∃ p, Classic.checkBytes src bs = some p ∧
      fromBytes cfg.host pr features out = some (bindReader reader (emit p.toList)) ∧
      ∀ (e : Classic.Env) (driver : Driver ISA.Imm KfuncId σ), HostContract reader e driver →
      ∀ (w : World σ) (fuel : Nat), budget p.size ≤ fuel →
        ∃ h, Classic.eval p e = .halt h ∧
          (Extended.runBytes cfg pr features out driver fuel (entry e w)).reason? =
            some (.exit (h.value.setWidth 64)) := by
  cases hi : Classic.checkBytes src bs with
  | none => simp [compileBytes, hi] at hb
  | some p =>
    simp [compileBytes, hi] at hb
    subst out
    have ok := emit_wellFormed p.toList reader pr
    have dec := (fromBytes_iff cfg.host pr features _ _).mpr ⟨ok, rfl⟩
    refine ⟨p, rfl, dec, ?_⟩
    intro e driver hc w fuel enough
    simp only [Extended.runBytes, dec, run_bindReader reader e driver hc]
    have hv := (Classic.checkBytes_iff.mp hi).2
    simpa using verify_correct (p := p.toList) (by simpa using hv) e cfg w fuel (by simpa using enough)

end Silmaril.Proofs.Machine.BPF.PlatformTranslation
