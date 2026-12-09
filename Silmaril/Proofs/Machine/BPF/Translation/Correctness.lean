module

public import Silmaril.Proofs.Machine.BPF.Translation.Simulation

public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation
open Silmaril.Machine.BPF.Extended

variable {H K σ : Type}

private theorem body {p : List ISA.Classic.Insn} {e : Classic.Env} {cfg : Config}
    (size : p.length ≤ 4096) (ok : p.all supported) (profile : PacketProfile p e)
    (n : Nat) {s : Classic.State} {t : State σ} {h : Classic.Halt}
    (pc : t.pc = label p s.pc) (data : Data cfg e s t)
    (src : Classic.run p.toArray e n s = .halt h) :
    Finishes cfg (emit (H := H) (K := K) p) (widen h.value) (6 * n) (.next t) := by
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
      have mem : i ∈ p := List.mem_of_getElem? hi
      let d := span (blocks (p.drop (s.pc + 1)))
      have off := offset (p.drop (s.pc + 1)) (by simp; omega)
      obtain ⟨path, bound, steps⟩ := simulate cfg e s t d i (by simp [d, span]) off hv
        (List.all_eq_true.mp ok i mem) (fun a k eq => profile a k (eq ▸ mem)) data
      have loc : Located (emit (H := H) (K := K) p) t.pc (lower d i) := by
        obtain ⟨hlen, eq⟩ := emit_split hi
        have hc := code_single p
        rw [eq] at hc
        rw [pc, ← hlen, emit, eq]
        exact located _ _ _ hc
      have cont : ∀ r : StepResult σ,
          Agrees cfg e s.pc (t.pc + (lower d i).length) d (Classic.execute e s i) r →
            Finishes cfg (emit (H := H) (K := K) p) (widen h.value) (6 * n) r := by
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
      intro fuel hf driver
      exact visits_run loc cont steps fuel (by omega) driver

theorem emit_correct {n : Nat} {p : List ISA.Classic.Insn} {e : Classic.Env} {h : Classic.Halt}
    (size : p.length ≤ 4096) (ok : p.all supported) (profile : PacketProfile p e)
    (src : Classic.run p.toArray e n {} = .halt h)
    (cfg : Config) (driver : Driver H K σ) (w : World σ) (fuel : Nat)
    (enough : budget n ≤ fuel) :
    (run cfg (emit p) driver fuel (entry e w)).reason? = some (.exit (h.value.setWidth 64)) := by
  have loc : Located (emit (H := H) (K := K) p) 0 prologue :=
    located [] prologue (blocks p).flatten (code_single p)
  have cont : ∀ r : StepResult σ,
      (∃ u, r = .next u ∧ u.pc = 3 ∧ Data cfg e {} u) →
        Finishes cfg (emit (H := H) (K := K) p) (widen h.value) (6 * n) r := by
    rintro _ ⟨u, rfl, pc, data⟩
    exact body size ok profile n (by simpa [label, span, prologue] using pc) data src
  exact visits_run loc cont (prologue_visits cfg e w) fuel enough driver

end Silmaril.Proofs.Machine.BPF.Translation
