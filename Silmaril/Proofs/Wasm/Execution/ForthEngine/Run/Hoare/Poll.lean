module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Hoare.Defs
public import Silmaril.Wasm.Logic.Total.Thms
public import Silmaril.Wasm.Logic.Instr.Thms

/-! # Propagating every permitted result of a step call -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
open Core Logic.Hoare Numerics
open Logic.Core (Post)

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {s : Store H} {f : Frame} {Q : Post H}
variable {ready : Store H → Prop} {call : Store H → Store H → Result → Prop}
variable {step : FuncIdx} {addr : Nat} {mode : Corr}

def Valid : Corr → Profile → HostSemantics H → Nat → FSpec H → Prop
  | .part => FSpecValid
  | .total => TFSpecAt

private theorem nullary {rest : List Admin} (bind : StepBinding ready f.module step addr)
    (valid : Valid mode P host addr (stepSpec ready call)) (hs : ready s)
    (next : ∀ t o, callPost f [] ((stepSpec ready call).post s []) t f o →
      seqPostT P host rest Q t f o) :
    Wp mode P host s f (.plain (.call step) :: rest) Q := by
  obtain ⟨fi, hfi⟩ := bind.present s hs
  cases mode with
  | total => exact TSafe.callIdx (vs₀ := []) (args := []) bind.index hfi valid ⟨hs, rfl⟩ next
  | part =>
    rintro (_ | n)
    · trivial
    refine Safe.callIdx (vs₀ := []) (args := []) bind.index hfi (valid n) ⟨hs, rfl⟩ ?_
    intro t o ho
    have h := next t o ho
    cases o <;> first | exact h | exact TSafe.safe h n

theorem test {scratch : LocalIdx} {back : LabelIdx} {x : BitVec 32}
    (hx : scratch.toNat < f.locals.length)
    (more : x = 0 → Q s (f.setLocal scratch (.i32 x)) (.br back.toNat []))
    (stop : x ≠ 0 → Q s (f.setLocal scratch (.i32 x)) (.normal [.i32 x])) :
    TWP P host s f (vals [.i32 x] ++ expression
      [.localTee scratch, .intTestOp .i32 .eqz, .brIf back, .localGet scratch]) Q := by
  apply Wp.localTee (m := .total) (us := []) (v := .i32 x)
  apply Wp.localSet (us := [.i32 x]) (v := .i32 x) hx
  apply Wp.intTestOp (us := []) (t := .i32) (x := x)
  apply TWP.brIf (us := [])
  · intro h
    apply more
    by_contra ne
    exact h (ite_eq_right (fun he => ne (eq_of_beq he)))
  · intro h
    have ne : x ≠ 0 := by rintro rfl; exact (by decide : (1 : BitVec 32) ≠ 0) h
    apply Wp.localGet (m := .total) (us := []) (v := .i32 x)
    · simp [Frame.local?, Frame.setLocal, hx]
    · exact Wp.of_vals (vs := [.i32 x]) (stop ne)

theorem poll_wp {scratch : LocalIdx} {back : LabelIdx} (bind : StepBinding ready f.module step addr)
    (valid : Valid mode P host addr (stepSpec ready call)) (hs : ready s)
    (hx : scratch.toNat < f.locals.length)
    (more : ∀ t, call s t (status 0) → ready t → Q t (f.setLocal scratch (.i32 0)) (.br back.toNat []))
    (stop : ∀ t x, call s t (status x) → x ≠ 0 → Q t (f.setLocal scratch (.i32 x)) (.normal [.i32 x]))
    (trap : ∀ t, call s t .trap → Q t f .trap)
    (throw : ∀ t a, call s t (.throw a) → Q t f (.throw a)) :
    Wp mode P host s f (expression (poll step scratch back)) Q := by
  apply nullary bind valid hs
  rintro t _ ⟨_, ⟨vs, rfl, x, rfl, hr, ha⟩ | ⟨rfl, hr, _⟩ | ⟨a, rfl, hr, _⟩⟩
  · exact test hx (fun he => by subst x; exact more t hr (ha rfl)) (stop t x hr)
  · exact trap t hr
  · exact throw t a hr

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
