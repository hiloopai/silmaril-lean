module

public import Silmaril.Machine.BNIL.Agreement.Defs
import Silmaril.Proofs.Machine.BNIL.Source

open Silmaril.Proofs.Machine.BNIL.Simulation

namespace Silmaril.Machine.BNIL.Agreement.Proofs

private theorem full (x : UInt64) : mask 64 x = x := UInt64.and_neg_one

private theorem narrow (x : UInt64) : mask 32 (mask 32 x) = mask 32 x := by
  simp [mask, UInt64.and_assoc, UInt64.and_self]

private def shr (x : UInt64) : UInt64 := mask 64 x >>> 7

private def llShift (x : UInt64) := mask 64 (mask 64 (shr x))

private def flag (x : UInt64) := truth (mask 64 x == 0)

private def firstPC (x : UInt64) := if mask 1 (flag x) != 0 then 4 else 5

private theorem firstPC_eq (x : UInt64) :
    firstPC x = if x == 0 then 4 else 5 := by
  unfold firstPC flag
  rw [full]
  cases x == 0 <;> rfl

private def directPC (x : UInt64) := if flag x != 0 then 3 else 4

private theorem directPC_eq (x : UInt64) :
    directPC x = if x == 0 then 3 else 4 := by
  unfold directPC flag
  rw [full]
  cases x == 0 <;> rfl

private def loopPC (x : UInt64) (yes no : Nat) :=
  if truth (mask 64 x != 0) != 0 then yes else no

private theorem loopPC_eq (x : UInt64) (yes no : Nat) :
    loopPC x yes no = if x == 0 then no else yes := by
  unfold loopPC
  rw [full]
  change (if truth (!(x == 0)) != 0 then yes else no) = _
  cases x == 0 <;> rfl

private theorem low (c : UInt64) : mask 32 (bump c) = bump c := narrow _

/-- A frame at the next shift. The two SSA predecessors select different
live slots. All other slots, including stale phi results, are unconstrained. -/
private inductive Cut (x : UInt64) : UInt64 → Frame → Prop where
  | startLL (sp) : Cut x 0 ⟨lengthLL, 0, none, 0, #[some x, some sp, none, none]⟩
  | startML (sp) : Cut x 0 ⟨lengthML, 0, none, 0,
      #[some x, some sp, none, none, none, none, none, none, none]⟩
  | startHL (sp) : Cut x 0 ⟨lengthHL, 0, none, 0,
      #[some x, some sp, none, none, none, none, none, none]⟩
  | ll (c sp b pred) : Cut x c ⟨lengthLL, 6, some pred, 0, #[some x, sp, b, some c]⟩
  | firstML (c a b d e g h i) : Cut x c ⟨lengthML, 6, some 5, 0,
      #[a, b, some x, d, some c, e, g, h, i]⟩
  | backML (c a b d e g h i) : Cut x c ⟨lengthML, 6, some 11, 0,
      #[a, b, d, e, g, h, some c, i, some x]⟩
  | firstHL (c a b d e g h) : Cut x c ⟨lengthHL, 4, some 0, 0,
      #[a, b, some x, some c, d, e, g, h]⟩
  | backHL (c a b d e g h) : Cut x c ⟨lengthHL, 4, some 8, 0,
      #[a, b, d, e, g, some c, h, some x]⟩

/-- At most five concrete steps per live pair. Unused ticks remain available
at the next cut. No transition changes the stack, memory or event prefix. -/
private theorem transfer (p : Program) (l : MemoryLayout) (tag : UInt64) (s : State)
    (n : Nat) {x c : UInt64} {f : Frame} (h : Cut x c f) :
    let out := sourceRun p l tag (n + 5) f [] s
    if x >>> 7 == 0 then out = .ok (bump c, s)
    else ∃ f' k, Cut (x >>> 7) (bump c) f' ∧ n ≤ k ∧ out = sourceRun p l tag k f' [] s := by
  dsimp only
  cases h with
  | startLL sp =>
    have step : sourceRun p l tag (n + 5)
          ⟨lengthLL, 0, none, 0, #[some x, some sp, none, none]⟩ [] s =
        sourceRun p l tag (n + 1) ⟨lengthLL, firstPC (llShift x), some 0, 0,
          #[some (llShift x), some sp, some (flag (llShift x)), some 1]⟩ [] s := by rfl
    simp only [step, firstPC_eq, llShift, shr, full]
    split
    · rfl
    · exact ⟨_, n, .ll _ (some sp) (some (flag (x >>> 7))) 5, Nat.le_refl _, rfl⟩
  | startML sp =>
    have step : sourceRun p l tag (n + 5) ⟨lengthML, 0, none, 0,
          #[some x, some sp, none, none, none, none, none, none, none]⟩ [] s =
        sourceRun p l tag (n + 1) ⟨lengthML, firstPC (shr x), some 0, 0,
          #[some x, some sp, some (shr x), some (flag (shr x)), some 1, none, none, none, none]⟩ [] s := by rfl
    simp only [step, firstPC_eq, shr, full]
    split
    · rfl
    · exact ⟨_, n, .firstML _ (some x) (some sp) (some (flag (x >>> 7))) none none none none,
        Nat.le_refl _, rfl⟩
  | startHL sp =>
    have step : sourceRun p l tag (n + 5) ⟨lengthHL, 0, none, 0,
          #[some x, some sp, none, none, none, none, none, none]⟩ [] s =
        sourceRun p l tag (n + 2) ⟨lengthHL, directPC (shr x), some 0, 0,
          #[some x, some sp, some (shr x), some 1, none, none, none, none]⟩ [] s := by rfl
    simp only [step, directPC_eq, shr, full]
    split
    · rfl
    · exact ⟨_, n + 2, .firstHL _ (some x) (some sp) none none none none, by omega, rfl⟩
  | ll c sp b pred =>
    have step : sourceRun p l tag (n + 5) ⟨lengthLL, 6, some pred, 0, #[some x, sp, b, some c]⟩ [] s =
        sourceRun p l tag (n + 2) ⟨lengthLL, loopPC (llShift x) 6 9, some 6, 0,
          #[some (llShift x), sp, b, some (mask 64 (mask 32 (bump c)))]⟩ [] s := by rfl
    simp only [step, loopPC_eq, llShift, shr, full, low]
    split
    · exact congrArg (fun y => Except.ok (y, s)) (low c)
    · exact ⟨_, n + 2, .ll _ sp b 6, by omega, rfl⟩
  | firstML c a b d e g h i =>
    have step : sourceRun p l tag (n + 5) ⟨lengthML, 6, some 5, 0,
          #[a, b, some x, d, some c, e, g, h, i]⟩ [] s =
        sourceRun p l tag (n + 2) ⟨lengthML, loopPC (shr x) 11 12, some 6, 0,
          #[a, b, some x, d, some c, some c, some (bump c), some x, some (shr x)]⟩ [] s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact congrArg (fun y => Except.ok (y, s)) (low c)
    · exact ⟨_, n + 1, .backML _ a b (some x) d (some c) (some c) (some x), by omega, rfl⟩
  | backML c a b d e g h i =>
    have step : sourceRun p l tag (n + 5) ⟨lengthML, 6, some 11, 0,
          #[a, b, d, e, g, h, some c, i, some x]⟩ [] s =
        sourceRun p l tag (n + 2) ⟨lengthML, loopPC (shr x) 11 12, some 6, 0,
          #[a, b, d, e, g, some c, some (bump c), some x, some (shr x)]⟩ [] s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact congrArg (fun y => Except.ok (y, s)) (low c)
    · exact ⟨_, n + 1, .backML _ a b d e g (some c) (some x), by omega, rfl⟩
  | firstHL c a b d e g h =>
    have step : sourceRun p l tag (n + 5) ⟨lengthHL, 4, some 0, 0,
          #[a, b, some x, some c, d, e, g, h]⟩ [] s =
        sourceRun p l tag (n + 1) ⟨lengthHL, loopPC (shr x) 4 9, some 8, 0,
          #[a, b, some x, some c, some c, some (bump c), some x, some (shr x)]⟩ [] s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact congrArg (fun y => Except.ok (y, s)) (low c)
    · exact ⟨_, n + 1, .backHL _ a b (some x) (some c) (some c) (some x), by omega, rfl⟩
  | backHL c a b d e g h =>
    have step : sourceRun p l tag (n + 5) ⟨lengthHL, 4, some 8, 0,
          #[a, b, d, e, g, some c, h, some x]⟩ [] s =
        sourceRun p l tag (n + 1) ⟨lengthHL, loopPC (shr x) 4 9, some 8, 0,
          #[a, b, d, e, some c, some (bump c), some x, some (shr x)]⟩ [] s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact congrArg (fun y => Except.ok (y, s)) (low c)
    · exact ⟨_, n + 1, .backHL _ a b d e (some c) (some x), by omega, rfl⟩

private theorem finish (p : Program) (l : MemoryLayout) (tag : UInt64) (s : State)
    (k fuel : Nat) {x c : UInt64} {f : Frame} (h : Cut x c f)
    (pos : 0 < k) (bound : x.toNat < 128 ^ k) (budget : 5 * k ≤ fuel) :
    sourceRun p l tag fuel f [] s = .ok (countGroups k x c, s) := by
  induction k generalizing fuel x c f with
  | zero => omega
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 5 := ⟨fuel - 5, by omega⟩
    have step := transfer p l tag s n h
    rw [countGroups]
    dsimp only at step
    split
    · rename_i hz
      rw [ite_eq_left hz] at step
      exact step
    · rename_i hz
      rw [ite_eq_right hz] at step
      obtain ⟨next, rest, cut, le, eq⟩ := step
      have small : (x >>> 7).toNat < 128 ^ k := by
        rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
        rw [Nat.pow_succ] at bound
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr bound
      have positive : 0 < k := by
        cases k with
        | zero =>
          rw [Nat.pow_zero] at small
          exact False.elim (hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by change _ = 0; omega))))
        | succ => omega
      exact eq.trans (ih rest cut positive small (by omega))

public theorem length_eq (p : Program) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (fuel : Nat) (hf : 50 ≤ fuel) (valid : l.valid = true)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) :
    run p l tag 3 [x, sp] s fuel = .ok (measured x, s) := by
  have bound : x.toNat < 128 ^ 10 := Nat.lt_trans x.toNat_lt (by decide)
  rw [run_eq _ _ _ _ _ _ _ valid]
  unfold entry
  rcases hp with hp | hp | hp <;> rw [hp]
  · exact finish p l tag s 10 fuel (.startLL sp) (by decide) bound hf
  · exact finish p l tag s 10 fuel (.startML sp) (by decide) bound hf
  · exact finish p l tag s 10 fuel (.startHL sp) (by decide) bound hf

end Silmaril.Machine.BNIL.Agreement.Proofs
