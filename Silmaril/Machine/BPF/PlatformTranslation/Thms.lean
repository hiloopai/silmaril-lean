module

public import Silmaril.Machine.BPF.PlatformTranslation.Defs
import Silmaril.Proofs.Machine.BPF.PlatformTranslation.Checked
import Silmaril.Proofs.Machine.BPF.PlatformTranslation.Correctness

public section
namespace Silmaril.Machine.BPF.PlatformTranslation
open ISA.Extended (Insn Profile KfuncId fromBytes wellFormed)
open Extended (Config Driver World State run)
open Translation (entry)
variable {H K H' K' σ : Type}

theorem compile_iff (p : List ISA.Classic.Insn) (q : List Symbolic) :
    compile p = some q ↔ Classic.verify p.toArray ∧ emit p = q := by simp [compile]

theorem install_contract [DecidableEq H] (reader : H) (e : Classic.Env) (d : Driver H K σ) :
    HostContract reader e (install reader e d) := by
  intro n req target
  simp [install, target]

theorem tag_roundtrip (op : Read) : Read.ofTag? (op.tag.setWidth 64) = some op :=
  Proofs.Machine.BPF.PlatformTranslation.tag_roundtrip op

theorem label_step {p : List ISA.Classic.Insn} {pc : Nat} {i : ISA.Classic.Insn}
    (hi : p[pc]? = some i) (n : Nat) :
    let d := span (blocks (pc + 1) (p.drop (pc + 1)))
    label p (pc + 1 + n) = label p pc + (lower pc d i).length + d n :=
  Proofs.Machine.BPF.PlatformTranslation.label_step hi n

/-- All displacements fit, including the conditional true-arm adjustment. -/
theorem offset (pc : Nat) (p : List ISA.Classic.Insn) (h : p.length < 4096)
    (n b : Nat) (hb : b ≤ 1) :
    (BitVec.ofNat 16 (span (blocks pc p) n + b)).toInt = ↑(span (blocks pc p) n + b) :=
  Proofs.Machine.BPF.PlatformTranslation.offset pc p h n b hb

/-- The symbolic target agrees with every verified filter, in every classic environment. -/
theorem verify_correct {p : List ISA.Classic.Insn} (verified : Classic.verify p.toArray)
    (e : Classic.Env) (cfg : Config) (w : World σ) (fuel : Nat) (enough : budget p.length ≤ fuel) :
    ∃ h, Classic.eval p.toArray e = .halt h ∧
      (run cfg (emit p) (host e) fuel (entry e w)).reason? = some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.PlatformTranslation.verify_correct verified e cfg w fuel enough

theorem bindReader_map (reader : H) (q : List Symbolic) (f : H → H') (g : K → K') :
    (bindReader reader q).map (Insn.map f g) = bindReader (f reader) q :=
  Proofs.Machine.BPF.PlatformTranslation.bindReader_map reader q f g

/-- Substitution preserves the entire target run, for every budget and initial state. -/
theorem run_bindReader (reader : H) (e : Classic.Env) (driver : Driver H K σ)
    (hc : HostContract reader e driver) (q : List Symbolic) (cfg : Config)
    (fuel : Nat) (s : State σ) :
    run cfg (bindReader reader q) driver fuel s = run cfg q (host e) fuel s :=
  Proofs.Machine.BPF.PlatformTranslation.run_bindReader reader e driver hc q cfg fuel s

theorem compile_correct {p : List ISA.Classic.Insn} {q : List Symbolic}
    (compiled : compile p = some q) (reader : H) (e : Classic.Env) (d : Driver H K σ)
    (hc : HostContract reader e d) (cfg : Config) (w : World σ) (fuel : Nat)
    (enough : budget p.length ≤ fuel) :
    ∃ h, Classic.eval p.toArray e = .halt h ∧
      (run cfg (bindReader reader q) d fuel (entry e w)).reason? =
        some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.PlatformTranslation.compile_correct compiled reader e d hc cfg w fuel enough

/-- Both translations agree on the domain of the core-only compiler. -/
theorem agrees_with_core {p : List ISA.Classic.Insn} {q : List (Insn H K)}
    (compiled : Translation.compile p = some q) (e : Classic.Env)
    (profile : Translation.PacketProfile p e) (cfg : Config) (d : Driver H K σ) (w : World σ) :
    (run cfg (emit p) (host e) (budget p.length) (entry e w)).reason? =
      (run cfg q d (Translation.budget p.length) (entry e w)).reason? :=
  Proofs.Machine.BPF.PlatformTranslation.agrees_with_core compiled e profile cfg d w

/-- Only the helper family is needed, even for packet reads. -/
theorem emit_wellFormed (p : List ISA.Classic.Insn) (reader : ISA.Imm) (pr : Profile) :
    (bindReader reader (emit p)).all (wellFormed pr features) :=
  Proofs.Machine.BPF.PlatformTranslation.emit_wellFormed p reader pr

theorem compileBytes_commutes (src dst : ISA.Endian) (reader : ISA.Imm)
    (p : List ISA.Classic.Insn) (pr : Profile) :
    (compileBytes src dst reader (ISA.Classic.toBytes src p)).bind (fromBytes dst pr features) =
      (compile p).map (bindReader reader) :=
  Proofs.Machine.BPF.PlatformTranslation.compileBytes_commutes src dst reader p pr

/-- Includes noncanonical source bytes accepted by the loose classic decoder. -/
theorem runBytes_correct {src : ISA.Endian} {bs out : List ISA.Byte} (cfg : Config)
    (pr : Profile) (reader : ISA.Imm) (hb : compileBytes src cfg.host reader bs = some out) :
    ∃ p, Classic.checkBytes src bs = some p ∧
      fromBytes cfg.host pr features out = some (bindReader reader (emit p.toList)) ∧
      ∀ (e : Classic.Env) (driver : Driver ISA.Imm KfuncId σ), HostContract reader e driver →
      ∀ (w : World σ) (fuel : Nat), budget p.size ≤ fuel →
        ∃ h, Classic.eval p e = .halt h ∧
          (Extended.runBytes cfg pr features out driver fuel (entry e w)).reason? =
            some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.PlatformTranslation.runBytes_correct cfg pr reader hb

end Silmaril.Machine.BPF.PlatformTranslation
