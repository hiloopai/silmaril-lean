module

public import Silmaril.Machine.BPF.Safety.Defs
import Silmaril.Proofs.Machine.BPF.Safety.State
import Silmaril.Proofs.Machine.BPF.Safety.Memory
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Safety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Safety
open Extended ISA ISA.Extended
variable {H K σ : Type} {a : Facts} {s : State σ}

private def Matches (bs : List Facts) : StepResult σ → Prop
  | .next t => ∃ b ∈ bs, Covers b t
  | .stop (.exit _) _ => True
  | .stop (.fault _) _ => False

private theorem writeNext (h : Covers a s) {dst : Reg} (valid : dst.toNat < 10) (v : Word)
    (k : Int) : Matches [a.write dst k]
      (.next { s with pc := s.pc + k, regs := s.regs.put dst v }) :=
  ⟨_, .head _, write h valid v k⟩

private theorem packet_ok (h : Covers a s) (size : SmallSize) (off : Imm) :
    Matches [a.packet] (packetLoad s size off) := by
  unfold packetLoad
  dsimp only
  split
  · exact ⟨_, .head _, packet h _⟩
  · simp only [leave, h.top, Matches]

private theorem analyze_sound (cfg : Config) (h : Covers a s) (i : Core) {bs : List Facts}
    (ok : analyze a i = some bs) : Matches bs (coreStep cfg i s) := by
  cases i with
  | localCall | atomic => simp [analyze] at ok
  | alu w op dst src =>
    simp [analyze] at ok
    obtain ⟨⟨valid, old, readable⟩, rfl⟩ := ok
    obtain ⟨y, hy⟩ := source h readable
    have lhs : ∃ x, (if op = .mov then pure 0 else s.regs.get dst) = .ok x := by
      by_cases mov : op = .mov
      · exact ⟨0, by rw [ite_eq_left mov]; rfl⟩
      · rw [ite_eq_right mov]
        exact h.ready dst (old.resolve_left mov)
    obtain ⟨x, hx⟩ := lhs
    simp only [coreStep, execCore, hx, hy, State.write, ite_eq_right (Nat.not_le_of_gt valid)]
    exact writeNext h valid (alu w op x y) 1
  | neg w dst | swap _ _ dst =>
    simp [analyze] at ok
    obtain ⟨⟨valid, old⟩, rfl⟩ := ok
    obtain ⟨x, hx⟩ := h.ready dst old
    simp only [coreStep, execCore, hx, State.write, ite_eq_right (Nat.not_le_of_gt valid)]
    exact writeNext h valid _ 1
  | movsx w size dst src =>
    simp [analyze, -not_and] at ok
    obtain ⟨⟨valid, old, width⟩, rfl⟩ := ok
    obtain ⟨x, hx⟩ := h.ready src old
    simp only [coreStep, execCore, ite_eq_right width, hx, State.write,
      ite_eq_right (Nat.not_le_of_gt valid)]
    exact writeNext h valid _ 1
  | wide dst val =>
    cases val <;> simp [analyze] at ok
    obtain ⟨valid, rfl⟩ := ok
    simp only [coreStep, execCore, resolve, State.write, ite_eq_right (Nat.not_le_of_gt valid)]
    exact writeNext h valid _ 2
  | ja off | ja32 off =>
    cases ok
    simp only [coreStep, execCore, Int.add_assoc]
    exact ⟨_, .head _, advance h _⟩
  | jump w op dst src off =>
    simp [analyze] at ok
    obtain ⟨⟨old, readable⟩, rfl⟩ := ok
    obtain ⟨x, hx⟩ := h.ready dst old
    obtain ⟨y, hy⟩ := source h readable
    simp only [coreStep, execCore, hx, hy, Int.add_assoc, bind, Except.bind]
    by_cases taken : Extended.compare w op x y = true <;> simp only [taken, ↓reduceIte]
    · exact ⟨_, .head _, advance h _⟩
    · exact ⟨_, .tail _ (.head _), advance h _⟩
  | exit =>
    simp [analyze] at ok
    obtain ⟨x, hx⟩ := h.ready 0 ok.1
    simp only [coreStep, execCore, hx, leave, h.top]
    trivial
  | load size dst base off | loadSigned size dst base off =>
    simp [analyze] at ok
    obtain ⟨valid, rfl⟩ := ok
    obtain ⟨writable, addr, x, hx⟩ := load_ok h valid cfg
    simp only [coreStep, execCore, addr, hx, State.write, ite_eq_right (Nat.not_le_of_gt writable),
      bind, Except.bind]
    exact writeNext h writable _ 1
  | store size base off src =>
    simp [analyze] at ok
    obtain ⟨⟨valid, readable⟩, rfl⟩ := ok
    obtain ⟨w, hw⟩ := source h readable
    obtain ⟨addr, m, hm, covered⟩ := store_ok h valid cfg w
    simp only [coreStep, execCore, addr, hw, hm, bind, Except.bind]
    exact ⟨_, .head _, covered⟩
  | loadAbs size imm =>
    cases ok
    exact packet_ok h size imm
  | loadInd size src imm =>
    simp [analyze] at ok
    obtain ⟨old, rfl⟩ := ok
    obtain ⟨x, hx⟩ := h.ready src old
    simp only [coreStep, execCore, hx]
    exact packet_ok h size _

theorem models (cfg : Config) (p : Program H K) (env : Environment H K σ) :
    Verifier.Models (system cfg p env) Covers entry (transfer p) := by
  constructor
  · rintro _ ⟨world, ctx, rfl⟩
    exact start world ctx
  · intro a s bs h ok
    unfold transfer at ok
    rw [h.pc] at ok
    cases e : fetch p s.pc with
    | none => simp [e] at ok
    | some insn =>
      cases insn with
      | helper | kfunc => simp [e] at ok
      | core i =>
        simp only [e] at ok
        have sim := analyze_sound cfg h i ok
        constructor
        · intro reason t edge
          rw [← (step_core e _).mp edge] at sim
          exact sim
        · intro t edge
          rw [← (step_core e _).mp edge] at sim
          exact sim

end Silmaril.Proofs.Machine.BPF.Safety
