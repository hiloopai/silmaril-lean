module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Hoare.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
public import Silmaril.Wasm.Abstract.HostCall.Thms

/-! # Recovering the actual invocation from a finite or divergent poll -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Entry.Invocation Numerics Abstract Logic.Hoare

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {mi : ModuleInst} {idx : FuncIdx} {addr : Nat} {ready : Store H → Prop}
variable {s t : Store H} {f g : Frame} {scratch : LocalIdx} {back : LabelIdx}
variable {n : Nat} {cont : Expr} {is out : List Admin}

private abbrev suffix (scratch : LocalIdx) (back : LabelIdx) :=
  expression [.localTee scratch, .intTestOp .i32 .eqz, .brIf back, .localGet scratch]

private theorem oneStatus {vs : List Val} (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (h : Invoked P host addr s t (.values vs)) : ∃ x, vs = [.i32 x] := by
  rcases ok.result hs h with done | ⟨hz, _⟩
  · cases done; exact ⟨_, rfl⟩
  · exact ⟨0, Result.values.inj hz⟩

private theorem test_inv {x : BitVec 32} (hi : scratch.toNat < f.locals.length)
    (hex : LabelExit n cont is out)
    (run : Steps P host ⟨s, f, vals [.i32 x] ++ suffix scratch back⟩ ⟨t, g, is⟩) :
    t = s ∧ g = f.setLocal scratch (.i32 x) ∧
      ((x ≠ 0 ∧ is = (status x).toAdmin) ∨ (x = 0 ∧ ∃ rest, is = .plain (.br back) :: rest)) := by
  let Q : Logic.Core.Post H := fun t g o =>
    t = s ∧ g = f.setLocal scratch (.i32 x) ∧
      ((x ≠ 0 ∧ o = .normal [.i32 x]) ∨ (x = 0 ∧ o = .br back.toNat []))
  have wp : TWP P host s f (vals [.i32 x] ++ suffix scratch back) Q :=
    poll_test_twp hi (fun h => ⟨rfl, rfl, .inr ⟨h, rfl⟩⟩) (fun h => ⟨rfl, rfl, .inl ⟨h, rfl⟩⟩)
  rcases wp.hwp.sound run with ⟨c, hc⟩ | ⟨o, exit, ht, hg, hr⟩
  · exact (labelExit_stuck hex c hc).elim
  refine ⟨ht, hg, ?_⟩
  rcases hr with ⟨hn, rfl⟩ | ⟨hz, rfl⟩
  · exact .inl ⟨hn, exit⟩
  · obtain ⟨l, rest, hl, he⟩ := exit
    obtain rfl := Idx.toNat_injective hl
    exact .inr ⟨hz, rest, he⟩

theorem poll_inv (ok : StepOK P host mi idx addr ready) (hs : ready s) (hf : f.module = mi)
    (hi : scratch.toNat < f.locals.length) (hex : LabelExit n cont is out)
    (run : Steps P host ⟨s, f, expression (poll idx scratch back)⟩ ⟨t, g, is⟩) :
    (∃ r, Invoked P host addr s t r ∧ Stops r ∧ is = r.toAdmin) ∨
      (Invoked P host addr s t (status 0) ∧ g = f.setLocal scratch (.i32 0) ∧
        ∃ rest, is = .plain (.br back) :: rest) := by
  obtain ⟨fi, lookup, sig⟩ := ok.bound s hs
  obtain ⟨u, r, hr, tail⟩ :=
    (call_seq_iff (ws := []) (args := []) (rest := suffix scratch back)
      (hf ▸ ok.index) lookup sig rfl (pastCall_exit hex)).mp run
  have h := (continuation_iff (labelExit_stuck hex)).mp tail
  cases r with
  | trap =>
    obtain ⟨rfl, _, he⟩ := Config.mk.inj h
    exact .inl ⟨_, hr, .trap, he⟩
  | throw a =>
    obtain ⟨rfl, _, he⟩ := Config.mk.inj h
    exact .inl ⟨_, hr, .throw a, he⟩
  | values vs =>
    obtain ⟨x, rfl⟩ := oneStatus ok hs hr
    obtain ⟨rfl, hg, done | more⟩ := test_inv hi hex h
    · exact .inl ⟨status x, hr, .code done.1, done.2⟩
    · obtain ⟨rfl, hb⟩ := more
      exact .inr ⟨hr, hg, hb⟩

theorem poll_div (ok : StepOK P host mi idx addr ready) (hs : ready s) (hf : f.module = mi)
    (hi : scratch.toNat < f.locals.length)
    (h : Diverges P host ⟨s, f, expression (poll idx scratch back)⟩) :
    Diverges P host ⟨s, f, [.plain (.call idx)]⟩ := by
  rcases diverges_seq_split (es := [.plain (.call idx)]) (rest := suffix scratch back) h with
    inside | ⟨⟨t, g, _⟩, vs, hrun, rfl, tail⟩
  · exact inside
  obtain ⟨fi, lookup, sig⟩ := ok.bound s hs
  obtain ⟨rfl, hr⟩ := (call_iff (args := []) (r := .values vs) (hf ▸ ok.index) lookup sig rfl).mp hrun
  obtain ⟨x, rfl⟩ := oneStatus ok hs hr
  exact (twp_terminates (poll_test_twp (Q := fun _ _ _ => True) hi
    (fun _ => trivial) (fun _ => trivial)) tail).elim

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
