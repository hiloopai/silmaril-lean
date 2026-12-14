module

public import Silmaril.Wasm.Execution.ForthSource.Spec
public import Silmaril.Calculi.Forth.Thms
import Silmaril.Proofs.Wasm.Execution.ForthSource.Expansion
import Silmaril.Proofs.Wasm.Execution.ForthSource.Packing

/-! # Comparing the signed machine with the Wasm interpreter's bounded specification -/

namespace Silmaril.Wasm.Execution.ForthSource.Proofs

open Silmaril.Calculi.Forth Variants.Signed

public theorem erase {src : Source} {ws : Body} {ks : List Body} {p : Program}
    (e : Expands src ws ks p) (s : List Cell) :
    (machine src).run p.fuel ⟨ws, s, ks⟩ =
      (machine src).run (p.ops.length + 1) ⟨p.ops.map Op.source, s, []⟩ := by
  induction e generalizing s with
  | halt => rfl
  | ret e ih => exact ih s
  | @call a body ws ks p hd _ ih =>
    have step : (machine src).step ⟨.call a :: ws, s, ks⟩ = .more ⟨body, s, ws :: ks⟩ := by
      simp [Machine.step, machine, hd]
    rw [Program.advance, Machine.run, step]
    exact ih s
  | @emit op ws ks p _ ih =>
    change (machine src).run (p.fuel + 1) ⟨op.source :: ws, s, ks⟩ =
      (machine src).run (p.ops.length + 1 + 1) ⟨op.source :: p.ops.map Op.source, s, []⟩
    cases hw : op.source with
    | call | branch => cases op <;> cases hw
    | lit a => exact ih (a :: s)
    | prim prim =>
      cases ha : (machine src).applyPrim prim s with
      | error err => simp [Machine.run, Machine.step, ha]
      | ok t => simpa only [Machine.run, Machine.step, ha] using ih t

private theorem op_step (op : Op) {s : List Cell} {d : Nat}
    (h : op.next s.length = some d) (src : Source) (ws : Body) (ks : List Body)
    (rest : ForthVM.Code) :
    ∃ t, (machine src).step ⟨op.source :: ws, s, ks⟩ = .more ⟨ws, t, ks⟩ ∧
      ForthVM.machine.step ⟨op.target :: rest, s, []⟩ = .more ⟨rest, t, []⟩ ∧
      t.length = d := by
  rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩ <;> cases op <;> cases h <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem flat_agrees (src : Source) (ops : List Op) (s : List Cell)
    (ok : check ops s.length = .ok ()) :
    ∃ v, (machine src).run (ops.length + 1) ⟨ops.map Op.source, s, []⟩ = some (.ok [v]) ∧
      ForthVM.bounded (ops.map Op.target) s = some (.ok [v]) := by
  induction ops generalizing s with
  | nil =>
    simp only [check] at ok
    split at ok
    · cases ok
    split at ok
    · rename_i he
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp he
      exact ⟨x, rfl, rfl⟩
    · cases ok
  | cons op rest ih =>
    rw [check] at ok
    split at ok
    · cases ok
    have small : s.length ≤ 2 := by omega
    cases hd : op.next s.length with
    | none => simp [hd] at ok
    | some d =>
      obtain ⟨t, h1, h2, ht⟩ := op_step op hd src (rest.map Op.source) [] (rest.map Op.target)
      obtain ⟨v, hs, hv⟩ := ih t (by simpa [ht, hd] using ok)
      refine ⟨v, ?_, ?_⟩
      · simpa only [List.length_cons, List.map_cons, Machine.run, h1] using hs
      · simpa only [List.map_cons, ForthVM.bounded, small, ↓reduceIte, h2] using hv

public theorem expansion_agrees {src : Source} {ws : Body} {ks : List Body} {p : Program}
    (e : Expands src ws ks p) (s : List Cell) (ok : check p.ops s.length = .ok ()) :
    ∃ v, (machine src).run p.fuel ⟨ws, s, ks⟩ = some (.ok [v]) ∧
      ForthVM.bounded (p.ops.map Op.target) s = some (.ok [v]) := by
  rw [erase e s]
  exact flat_agrees src p.ops s ok

public theorem compile_correct {text : String} {p : Program} (h : compile text = .ok p)
    (input : Int) :
    ∃ v : Cell,
      (∀ n, p.fuel ≤ n → Variants.Signed.interpret 32 text n [input] = .ok [v.toInt]) ∧
      ForthVM.bounded (ForthVM.unpack 8 p.code) [BitVec.ofInt 32 input] = some (.ok [v]) ∧
      ForthVM.spec p.code (BitVec.ofInt 32 input) = v.setWidth 64 := by
  obtain ⟨parsed, hp, cert⟩ := compile_iff.mp h
  obtain ⟨v, hs, ht⟩ := expansion_agrees cert.expansion [BitVec.ofInt 32 input] cert.shape
  have bounded : ForthVM.bounded (ForthVM.unpack 8 p.code) [BitVec.ofInt 32 input] =
      some (.ok [v]) := by
    rw [Program.code, unpack_pack _ cert.length 8 cert.length]
    exact ht
  refine ⟨v, ?_, bounded, by rw [ForthVM.spec, bounded]; rfl⟩
  intro n hn
  have source : Variants.Signed.run 32 parsed n [input] = some (.ok [v]) := run_stable hs hn
  simp [Variants.Signed.interpret, hp, source]

end Silmaril.Wasm.Execution.ForthSource.Proofs
