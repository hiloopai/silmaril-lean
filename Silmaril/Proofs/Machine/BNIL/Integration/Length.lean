module

public import Silmaril.Machine.BNIL.Integration.Defs
public import Silmaril.Machine.BNIL.Ninja.Thms
import Silmaril.Machine.BNIL.Agreement.Defs

namespace Silmaril.Machine.BNIL.Integration.Proofs

open Ninja

private def follow (p : Lift) (l : MemoryLayout) (tag : UInt64) (n : Nat) (f : Cursor) (s : State) :=
  Witness.follow p l tag n (.active f) s

private theorem full (x : UInt64) : mask 64 x = x := UInt64.and_neg_one

private def shr (x : UInt64) : UInt64 := mask 64 x >>> 7

private def llShift (x : UInt64) := mask 64 (shr x)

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

/-- A decoded cursor about to shift. Only the remainder and the presence
of a counter matter for progress. Each SSA edge selects its own live slots. -/
private inductive Cut (x : UInt64) : Cursor → Prop where
  | startLL (sp) : Cut x ⟨lengthLL, 0, none, #[some x, some sp, none, none]⟩
  | startML (sp) : Cut x ⟨lengthML, 0, none,
      #[some x, some sp, none, none, none, none, none, none, none]⟩
  | startHL (sp) : Cut x ⟨lengthHL, 0, none,
      #[some x, some sp, none, none, none, none, none, none]⟩
  | ll (c sp b pred) : Cut x ⟨lengthLL, 6, some pred, #[some x, sp, b, some c]⟩
  | firstML (c a b d e g h i) : Cut x ⟨lengthML, 6, some 5,
      #[a, b, some x, d, some c, e, g, h, i]⟩
  | backML (c a b d e g h i) : Cut x ⟨lengthML, 6, some 11,
      #[a, b, d, e, g, h, some c, i, some x]⟩
  | firstHL (c a b d e g h) : Cut x ⟨lengthHL, 4, some 0,
      #[a, b, some x, some c, d, e, g, h]⟩
  | backHL (c a b d e g h) : Cut x ⟨lengthHL, 4, some 8,
      #[a, b, d, e, g, some c, h, some x]⟩

/-- Within three source blocks, return or reach the next shift. We leave
identification of the result to preservation and program agreement. -/
private theorem transfer (p : Lift) (l : MemoryLayout) (tag : UInt64) (s : State)
    (n : Nat) {x : UInt64} {f : Cursor} (h : Cut x f) :
    let out := follow p l tag (n + 3) f s
    if x >>> 7 == 0 then ∃ r, out = some r
    else ∃ f' k, Cut (x >>> 7) f' ∧ n ≤ k ∧ out = follow p l tag k f' s := by
  dsimp only
  cases h with
  | startLL sp =>
    have step : follow p l tag (n + 3)
          ⟨lengthLL, 0, none, #[some x, some sp, none, none]⟩ s =
        follow p l tag (n + 2) ⟨lengthLL, firstPC (llShift x), some 0,
          #[some (llShift x), some sp, some (flag (llShift x)), some 1]⟩ s := by rfl
    simp only [step, firstPC_eq, llShift, shr, full]
    split
    · exact ⟨.ok (1, s), rfl⟩
    · exact ⟨_, n + 1, .ll 1 (some sp) (some (flag (x >>> 7))) 5, by omega, rfl⟩
  | startML sp =>
    have step : follow p l tag (n + 3) ⟨lengthML, 0, none,
          #[some x, some sp, none, none, none, none, none, none, none]⟩ s =
        follow p l tag (n + 2) ⟨lengthML, firstPC (shr x), some 0,
          #[some x, some sp, some (shr x), some (flag (shr x)), some 1, none, none, none, none]⟩ s := by rfl
    simp only [step, firstPC_eq, shr, full]
    split
    · exact ⟨.ok (1, s), rfl⟩
    · exact ⟨_, n + 1, .firstML 1 (some x) (some sp) (some (flag (x >>> 7))) none none none none,
        by omega, rfl⟩
  | startHL sp =>
    have step : follow p l tag (n + 3) ⟨lengthHL, 0, none,
          #[some x, some sp, none, none, none, none, none, none]⟩ s =
        follow p l tag (n + 2) ⟨lengthHL, directPC (shr x), some 0,
          #[some x, some sp, some (shr x), some 1, none, none, none, none]⟩ s := by rfl
    simp only [step, directPC_eq, shr, full]
    split
    · exact ⟨.ok (1, s), rfl⟩
    · exact ⟨_, n + 2, .firstHL 1 (some x) (some sp) none none none none, by omega, rfl⟩
  | ll c sp b pred =>
    have step : follow p l tag (n + 3) ⟨lengthLL, 6, some pred, #[some x, sp, b, some c]⟩ s =
        follow p l tag (n + 2) ⟨lengthLL, loopPC (llShift x) 6 9, some 6,
          #[some (llShift x), sp, b, some (mask 32 (Agreement.bump c))]⟩ s := by rfl
    simp only [step, loopPC_eq, llShift, shr, full]
    split
    · exact ⟨.ok (mask 32 (mask 32 (Agreement.bump c)), s), rfl⟩
    · exact ⟨_, n + 2, .ll (mask 32 (Agreement.bump c)) sp b 6, by omega, rfl⟩
  | firstML c a b d e g h i =>
    have step : follow p l tag (n + 3) ⟨lengthML, 6, some 5,
          #[a, b, some x, d, some c, e, g, h, i]⟩ s =
        follow p l tag (n + 2) ⟨lengthML, loopPC (shr x) 11 12, some 6,
          #[a, b, some x, d, some c, some c, some (Agreement.bump c), some x, some (shr x)]⟩ s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact ⟨.ok (mask 32 (Agreement.bump c), s), rfl⟩
    · exact ⟨_, n + 1, .backML (Agreement.bump c) a b (some x) d (some c) (some c) (some x), by omega, rfl⟩
  | backML c a b d e g h i =>
    have step : follow p l tag (n + 3) ⟨lengthML, 6, some 11,
          #[a, b, d, e, g, h, some c, i, some x]⟩ s =
        follow p l tag (n + 2) ⟨lengthML, loopPC (shr x) 11 12, some 6,
          #[a, b, d, e, g, some c, some (Agreement.bump c), some x, some (shr x)]⟩ s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact ⟨.ok (mask 32 (Agreement.bump c), s), rfl⟩
    · exact ⟨_, n + 1, .backML (Agreement.bump c) a b d e g (some c) (some x), by omega, rfl⟩
  | firstHL c a b d e g h =>
    have step : follow p l tag (n + 3) ⟨lengthHL, 4, some 0,
          #[a, b, some x, some c, d, e, g, h]⟩ s =
        follow p l tag (n + 1) ⟨lengthHL, loopPC (shr x) 4 9, some 8,
          #[a, b, some x, some c, some c, some (Agreement.bump c), some x, some (shr x)]⟩ s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact ⟨.ok (mask 32 (Agreement.bump c), s), by cases n <;> rfl⟩
    · exact ⟨_, n + 1, .backHL (Agreement.bump c) a b (some x) (some c) (some c) (some x), by omega, rfl⟩
  | backHL c a b d e g h =>
    have step : follow p l tag (n + 3) ⟨lengthHL, 4, some 8,
          #[a, b, d, e, g, some c, h, some x]⟩ s =
        follow p l tag (n + 1) ⟨lengthHL, loopPC (shr x) 4 9, some 8,
          #[a, b, d, e, some c, some (Agreement.bump c), some x, some (shr x)]⟩ s := by rfl
    simp only [step, loopPC_eq, shr, full]
    split
    · exact ⟨.ok (mask 32 (Agreement.bump c), s), by cases n <;> rfl⟩
    · exact ⟨_, n + 1, .backHL (Agreement.bump c) a b d e (some c) (some x), by omega, rfl⟩

private theorem finish (p : Lift) (l : MemoryLayout) (tag : UInt64) (s : State)
    (k fuel : Nat) {x : UInt64} {f : Cursor} (h : Cut x f)
    (pos : 0 < k) (bound : x.toNat < 128 ^ k) (budget : 3 * k ≤ fuel) :
    ∃ out, follow p l tag fuel f s = some out := by
  induction k generalizing fuel x f with
  | zero => omega
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel - 3, by omega⟩
    have step := transfer p l tag s n h
    dsimp only at step
    split at step
    · exact step
    · rename_i hz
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
      rw [eq]
      exact ih rest cut positive small (by omega)

public theorem length_exists (p : Lift) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) :
    ∃ out, Exec p l ⟨tag, 3, [x, sp]⟩ s out := by
  have bound : x.toNat < 128 ^ 10 := Nat.lt_trans x.toNat_lt (by decide)
  suffices ∃ out, outcome? p l ⟨tag, 3, [x, sp]⟩ s 30 = some out by
    obtain ⟨out, ok⟩ := this
    exact ⟨out, exec_iff.mpr ⟨30, ok⟩⟩
  simp only [outcome?, start]
  rcases hp with hp | hp | hp <;> rw [hp]
  · exact finish p l tag s 10 30 (.startLL sp) (by decide) bound (by decide)
  · exact finish p l tag s 10 30 (.startML sp) (by decide) bound (by decide)
  · exact finish p l tag s 10 30 (.startHL sp) (by decide) bound (by decide)

end Silmaril.Machine.BNIL.Integration.Proofs
