module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples.Defs

public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples.Proofs

open Normalization Normalization.Examples Normalization.Institution
open Silmaril.Semantics.NondeterministicTrace
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Region (Eval Follow)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open Silmaril.Isotope.Semantics (encodeValue)

local notation "Bit" => Value (Atoms Sorts)
local notation "C" => AtomValues.carrier (κ := Sorts)
local notation "event" => emits logger.raw

private theorem replies (s t : Log) (x : Bit) :
    event PUnit.unit .unit s x t ↔
      (x = .inr (.inr .unit) ∧ t = s * back) ∨ (x = .inl .unit ∧ t = s * stop) := by
  unfold emits
  change (∃ w, (x, w) ∈ Finite.outcomes (pollReplies >>= pure ∘ encodeValue C reply) ∧ s * w = t) ↔ _
  rw [Finite.outcomes_bind_pure]
  simp [pollReplies, Set.image_insert_eq, eq_comm]
  change (∃ w, ((x, w) = (.inr (.inr .unit), back) ∨ (x, w) = (.inl .unit, stop)) ∧ t = s * w) ↔ _
  simp [or_and_right, exists_or]

private abbrev code := (normalize admitted).val.code.erase
private def send : LambdaSSA.Region sig.Instr := .br 0 (.pair .unit (.pair (.var 0) .unit))
private def row : LambdaSSA.Region sig.Instr :=
  .let₂ (.var 0) (.let₂ (.var 0) (.case (.op PUnit.unit .unit) (.br 1 (.var 2)) send))

private theorem compiled : code = .cfg send 1 (fun _ => row) := by
  change LambdaSSA.Region.cfg send 1 _ = _
  congr 1
  funext i
  rw [Fin.eq_zero i]
  rfl

private def packet (b : Bit) : Bit := .pair .unit (.pair b .unit)
private def written : Bit := .inr .unit

private theorem step (env : Env (Atoms Sorts)) (b : Bit) (s t : Log) (i : Nat) (v : Bit) :
    Eval event (extend env (packet b)) row s i v t ↔
      (i = 0 ∧ v = packet written ∧ t = s * back) ∨ (i = 1 ∧ v = b ∧ t = s * stop) := by
  constructor
  · intro h
    cases h with
    | let₂ p next =>
      cases p
      cases next with
      | let₂ q test =>
        cases q
        cases test with
        | case_inl call br =>
          cases call with
          | op arg ret =>
            cases arg
            rcases (replies _ _ _).mp ret with ⟨impossible, _⟩ | ⟨_, rfl⟩
            · contradiction
            · cases br with | br val => cases val; exact .inr ⟨rfl, rfl, rfl⟩
        | case_inr call br =>
          cases call with
          | op arg ret =>
            cases arg
            rcases (replies _ _ _).mp ret with ⟨eq, rfl⟩ | ⟨impossible, _⟩
            · cases eq
              cases br with
              | br val =>
                cases val with
                | pair x y =>
                  cases x
                  cases y with | pair z w => cases z; cases w; exact .inl ⟨rfl, rfl, rfl⟩
            · contradiction
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact .let₂ .var (.let₂ .var (.case_inr (.op .unit ((replies _ _ _).mpr (.inl ⟨rfl, rfl⟩)))
        (.br (.pair .unit (.pair .var .unit)))))
    · exact .let₂ .var (.let₂ .var (.case_inl (.op .unit ((replies _ _ _).mpr (.inr ⟨rfl, rfl⟩)))
        (.br .var)))

private def finalBit (b : Bit) : Nat → Bit
  | 0 => b
  | _ + 1 => written

private theorem written_fixed (n : Nat) : finalBit written n = written := by
  cases n <;> rfl

private theorem sound {env : Env (Atoms Sorts)} {n i j : Nat} {bs : Fin n → LambdaSSA.Region sig.Instr}
    {x y : Bit} {s t : Log} (run : Follow event env bs i x s j y t) :
    n = 1 → (∀ k, bs k = row) → i = 0 → ∀ b, x = packet b →
      ∃ k, j = 0 ∧ y = finalBit b k ∧ t = s * word k := by
  induction run using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | exit out => intro hn _ hi; omega
  | step inside h tail _ ih =>
    rintro rfl shape rfl b rfl
    rw [shape] at h
    rcases (step _ _ _ _ _ _).mp h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨k, k0, kv, kt⟩ := ih rfl shape rfl written rfl
      exact ⟨k + 1, k0, kv.trans (written_fixed k), kt.trans (mul_assoc _ _ _)⟩
    · cases tail with
      | exit _ => exact ⟨0, rfl, rfl, rfl⟩
      | step impossible _ _ => omega
  | _ => trivial

private theorem complete (env : Env (Atoms Sorts)) (b : Bit) (s : Log) (k : Nat) :
    Follow event env (fun _ : Fin 1 => row) 0 (packet b) s 0 (finalBit b k) (s * word k) := by
  induction k generalizing b s with
  | zero =>
    exact .step (by decide) ((step env b s _ _ _).mpr (.inr ⟨rfl, rfl, rfl⟩)) (.exit (by decide))
  | succ k ih =>
    have rest := ih written (s * back)
    rw [written_fixed, mul_assoc] at rest
    exact .step (by decide) ((step env b s _ _ _).mpr (.inl ⟨rfl, rfl, rfl⟩)) rest

private theorem pair_result (n : Nat) : (0, finalBit (.inl .unit) n) = result n := by
  cases n <;> rfl

theorem exact_words (v : Result Sorts) (w : Log) :
    (v, w) ∈ (targetOp (I := port) Log (normalize admitted).val logger initial).outcomes ↔
      ∃ k, v = result k ∧ w = word k := by
  let env := Entry.inputEnv port.context (toRecord port.context initial)
  change Eval event env code 1 v.1 v.2 w ↔ _
  rw [compiled]
  constructor
  · intro h
    cases h with
    | cfg first rest =>
      cases first with
      | br val =>
        cases val with
        | pair x y =>
          cases x
          cases y with
          | pair z u =>
            cases z
            cases u
            obtain ⟨k, index, value, log⟩ := sound rest rfl (fun _ => rfl) rfl (.inl .unit) rfl
            exact ⟨k, (Prod.ext index value).trans (pair_result k), log.trans (one_mul _)⟩
  · rintro ⟨k, rfl, rfl⟩
    rw [← pair_result]
    have h := complete env (.inl .unit) 1 k
    rw [one_mul] at h
    exact .cfg (.br (.pair .unit (.pair .var .unit))) h

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples.Proofs
