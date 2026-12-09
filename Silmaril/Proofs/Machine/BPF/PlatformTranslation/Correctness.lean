module

public import Silmaril.Proofs.Machine.BPF.PlatformTranslation.Simulation
import Silmaril.Machine.BPF.Classic.Thms
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF.Extended
open Silmaril.Machine.BPF.Translation (Agrees Data entry widen)
variable {H K σ : Type}

private theorem body {p : List ISA.Classic.Insn} {e : Classic.Env} {cfg : Config}
    (size : p.length ≤ 4096) (n : Nat) {s : Classic.State} {t : State σ} {h : Classic.Halt}
    (pc : t.pc = label p s.pc) (data : Data cfg e s t)
    (src : Classic.run p.toArray e n s = .halt h) :
    Finishes cfg e (emit p) (widen h.value) (8 * n) (.next t) := by
  induction n generalizing s t with
  | zero => cases src
  | succ n ih =>
    simp only [Classic.run, Classic.step, List.getElem?_toArray] at src
    cases hi : p[s.pc]? with
    | none => simp [hi] at src
    | some i =>
      rw [hi] at src
      have hv : Classic.validOperands i := by
        by_cases hn : Classic.validOperands i
        · exact hn
        · simp [Classic.execute, hn] at src
      obtain ⟨index, _⟩ := List.getElem?_eq_some_iff.mp hi
      let d := span (blocks (s.pc + 1) (p.drop (s.pc + 1)))
      have off := offset (s.pc + 1) (p.drop (s.pc + 1)) (by simp; omega)
      obtain ⟨path, bound, steps⟩ := simulate cfg e s t d i (by simp [d, span]) off hv
        (by omega) data
      have loc : Located (emit p) t.pc (lower s.pc d i) := by
        obtain ⟨hlen, eq⟩ := emit_split hi
        have hc := code_single p
        rw [eq] at hc
        rw [pc, ← hlen, eq]
        exact located _ _ _ hc
      have cont : ∀ r : StepResult σ,
          Agrees cfg e s.pc (t.pc + (lower s.pc d i).length) d (Classic.execute e s i) r →
            Finishes cfg e (emit p) (widen h.value) (8 * n) r := by
        intro r agree
        cases hs : Classic.execute e s i with
        | ub _ => simp [hs] at src
        | halt v =>
          simp [hs] at src
          subst v
          rw [hs] at agree
          cases r <;> first | contradiction | exact agree
        | next s' =>
          simp only [hs] at src
          rw [hs] at agree
          cases r with
          | stop _ _ => contradiction
          | next t' =>
            obtain ⟨hl, ht, data'⟩ := agree
            apply ih _ data' src
            have hlab := label_step hi (s'.pc - (s.pc + 1))
            rw [Nat.add_sub_of_le hl] at hlab
            rw [ht, pc, hlab]
            simp only [Int.natCast_add, d]
      intro fuel hf
      exact visits_run loc cont steps fuel (by omega)

theorem verify_correct {p : List ISA.Classic.Insn} (verified : Classic.verify p.toArray)
    (e : Classic.Env) (cfg : Config) (w : World σ) (fuel : Nat) (enough : budget p.length ≤ fuel) :
    ∃ h, Classic.eval p.toArray e = .halt h ∧
      (run cfg (emit p) (host e) fuel (entry e w)).reason? = some (.exit (h.value.setWidth 64)) := by
  obtain ⟨table, checked, _⟩ := Classic.verify_ready verified
  have size := (Classic.analyze_size checked).2.1
  obtain ⟨v, src, eval⟩ := Classic.verify_sound verified e
  simp only [List.size_toArray] at size src
  refine ⟨v, eval, ?_⟩
  have loc : Located (emit p) 0 prologue :=
    located [] prologue (blocks 0 p).flatten (code_single p)
  have cont : ∀ r : StepResult σ,
      (∃ u, r = .next u ∧ u.pc = 3 ∧ Data cfg e {} u) →
        Finishes cfg e (emit p) (widen v.value) (8 * p.length) r := by
    rintro _ ⟨u, rfl, pc, data⟩
    apply body size _ _ data src
    simpa [label, span, prologue, Translation.prologue] using pc
  exact visits_run loc cont (visits_core (Translation.prologue_visits cfg e w)) fuel enough

/-- The pullback has only one possible external target. -/
theorem run_bindReader (reader : H) (e : Classic.Env) (driver : Driver H K σ)
    (hc : HostContract reader e driver) (q : List Symbolic) (cfg : Config)
    (fuel : Nat) (s : State σ) :
    run cfg (bindReader reader q) driver fuel s = run cfg q (host e) fuel s := by
  rw [bindReader, Extended.run_map]
  have pull : driver.pull (fun (_ : Unit) => reader) Empty.elim = host e := by
    funext n req
    apply hc
    simp only [Request.map]
    cases req.target with
    | inl _ => rfl
    | inr k => exact k.elim
  rw [pull]

end Silmaril.Proofs.Machine.BPF.PlatformTranslation
