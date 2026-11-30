module

public import Silmaril.Computability.BusyBeaver.ZFC549.Checker.Defs
public import Silmaril.Logic.SetTheory.Inductive.Classical
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Computability.BusyBeaver.ZFC549.Checker.Proofs

open Logic.SetTheory.Inductive

private theorem double_triangular (n : Nat) : 2 * triangular n = n * (n + 1) := by
  have hm : n * (n + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with h | h
    · simp [h]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [hs]
  unfold triangular
  omega

private theorem triangular_succ (n : Nat) : triangular (n + 1) = triangular n + n + 1 := by
  have h := double_triangular n
  have hs := double_triangular (n + 1)
  have he : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * n + 2 := by ring
  rw [he] at hs
  omega

private theorem triangular_mono {a b : Nat} (h : a ≤ b) :
    triangular a ≤ triangular b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, triangular_succ]
    omega

private theorem diagonal_bounds (n : Nat) :
    let d := (Nat.sqrt (8 * n + 1) - 1) / 2
    triangular d ≤ n ∧ n < triangular (d + 1) := by
  let r := Nat.sqrt (8 * n + 1)
  let d := (r - 1) / 2
  change triangular d ≤ n ∧ n < triangular (d + 1)
  have hr : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hlo : 2 * d + 1 ≤ r := by dsimp [d]; omega
  have hhi : r + 1 ≤ 2 * (d + 1) + 1 := by dsimp [d]; omega
  have hslo := (Nat.mul_self_le_mul_self hlo).trans (Nat.sqrt_le (8 * n + 1))
  have hshi := (Nat.lt_succ_sqrt (8 * n + 1)).trans_le (Nat.mul_self_le_mul_self hhi)
  have square (k : Nat) : (2 * k + 1) * (2 * k + 1) = 8 * triangular k + 1 := by
    have h : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
    rw [h, ← double_triangular]
    omega
  rw [square d] at hslo
  rw [square (d + 1)] at hshi
  omega

theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  let d := (Nat.sqrt (8 * n + 1) - 1) / 2
  obtain ⟨hl, hu⟩ := diagonal_bounds n
  change triangular d ≤ n at hl
  change n < triangular (d + 1) at hu
  rw [triangular_succ] at hu
  have ha : n - triangular d + (d - (n - triangular d)) = d := by omega
  change n - triangular d + triangular (n - triangular d + (d - (n - triangular d))) = n
  rw [ha]
  omega

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  let n := pair a b
  let d := (Nat.sqrt (8 * n + 1) - 1) / 2
  obtain ⟨hl, hu⟩ := diagonal_bounds n
  change triangular d ≤ n at hl
  change n < triangular (d + 1) at hu
  have hsum : d = a + b := by
    by_contra hn
    rcases (Nat.lt_or_gt_of_ne hn) with h | h
    · have hm := triangular_mono (Nat.succ_le_of_lt h)
      change triangular (d + 1) ≤ triangular (a + b) at hm
      unfold n pair at hu
      omega
    · have hm := triangular_mono (Nat.succ_le_of_lt h)
      change triangular (a + b + 1) ≤ triangular d at hm
      rw [triangular_succ] at hm
      unfold n pair at hl
      omega
  change (n - triangular d, d - (n - triangular d)) = (a, b)
  simp [hsum, n, pair]

private theorem pair_eq_pair_iff {a b x y : Nat} :
    pair a b = pair x y ↔ a = x ∧ b = y := by
  constructor
  · intro h
    simpa only [unpair_pair, Prod.mk.injEq] using congrArg unpair h
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem unpair_right_le (n : Nat) : (unpair n).2 ≤ n := by
  let d := (Nat.sqrt (8 * n + 1) - 1) / 2
  have h := (diagonal_bounds n).1
  change triangular d ≤ n at h
  have hd (k : Nat) : k ≤ triangular k := by
    induction k with
    | zero => decide
    | succ k ih => rw [triangular_succ]; omega
  exact (Nat.sub_le d _).trans ((hd d).trans h)

theorem decode_pack (cmd : Command) (rest : Nat) : decode (pack cmd rest) = (cmd, rest) := by
  cases cmd
  simp [decode, pack, unpair_pair]

theorem pack_decode (code : Nat) : pack (decode code).1 (decode code).2 = code := by
  simp only [decode, pack, pair_unpair]

private theorem decode_rest_le (code : Nat) : (decode code).2 ≤ code := by
  simp only [decode]
  exact (unpair_right_le _).trans
    ((unpair_right_le _).trans ((unpair_right_le _).trans (unpair_right_le _)))

theorem checkCandidate_ne_outOfFuel (code : Nat) (stack : Stack) :
    checkCandidate code stack ≠ .outOfFuel := by
  have enough (fuel code : Nat) (stack : Stack) (h : code < fuel) :
      checkWithin fuel code stack ≠ .outOfFuel := by
    induction fuel generalizing code stack with
    | zero => omega
    | succ fuel ih =>
      cases he : decode code with
      | mk cmd rest =>
        cases hs : step cmd stack with
        | none => simp [checkWithin, he, hs]
        | some next =>
          by_cases hh : next.top = 1
          · simp [checkWithin, he, hs, hh]
          by_cases hr : rest = 0
          · simp [checkWithin, he, hs, hh, hr]
          have hb := decode_rest_le code
          rw [he] at hb
          change rest ≤ code at hb
          simpa [checkWithin, he, hs, hh, hr] using ih (rest - 1) next (by omega)
  exact enough (code + 1) code stack (Nat.lt_succ_self code)

private theorem hits_of_checkWithin {fuel code : Nat} {stack last : Stack}
    (h : checkWithin fuel code stack = .hit last) : CandidateHits code stack last := by
  induction fuel generalizing code stack with
  | zero => simp [checkWithin] at h
  | succ fuel ih =>
    cases hd : decode code with
    | mk cmd rest =>
      cases hs : step cmd stack with
      | none => simp [checkWithin, hd, hs] at h
      | some next =>
        have hstep : step (decode code).1 stack = some next := by simp [hd, hs]
        by_cases ht : next.top = 1
        · simp [checkWithin, hd, hs, ht] at h
          subst last
          exact .finish hstep ht
        by_cases hr : rest = 0
        · simp [checkWithin, hd, hs, ht, hr] at h
        have hrest : (decode code).2 ≠ 0 := by simpa [hd] using hr
        apply CandidateHits.advance hstep ht hrest
        rw [hd]
        exact ih (by simpa [checkWithin, hd, hs, ht, hr] using h)

private theorem checkWithin_of_hits {code : Nat} {stack last : Stack}
    (h : CandidateHits code stack last) (fuel : Nat) (hfuel : code < fuel) :
    checkWithin fuel code stack = .hit last := by
  induction h generalizing fuel with
  | @finish code stack next hs ht =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hd : decode code with
      | mk cmd rest =>
        simp [hd] at hs
        simp [checkWithin, hd, hs, ht]
  | @advance code stack next last hs ht hr _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hb := decode_rest_le code
      have hnext := ih fuel (by omega)
      cases hd : decode code with
      | mk cmd rest =>
        simp [hd] at hs hr hnext
        simp [checkWithin, hd, hs, ht, hr, hnext]

theorem checkCandidate_hit_iff (code : Nat) (stack last : Stack) :
    checkCandidate code stack = .hit last ↔ CandidateHits code stack last :=
  ⟨hits_of_checkWithin, fun h => checkWithin_of_hits h (code + 1) (Nat.lt_succ_self code)⟩

theorem encode_injective {p q : Formula} (h : p.encode = q.encode) : p = q := by
  induction p generalizing q <;> cases q <;>
    simp_all [Formula.encode, pair_eq_pair_iff] <;> aesop

theorem wim_push_push (stack : Stack) (minor conclusion : Nat) :
    ((stack.push minor).push conclusion).wim =
      stack.push (pair 2 (pair conclusion minor)) := by
  simp [Stack.wim, Stack.cons, Stack.push, unpair_pair]

theorem finalClause_detachment (conclusion minor major : Nat) (stack : Stack) :
    finalClause 1 conclusion minor major stack =
      let (p, tail) := unpair stack.tail
      let (q, rest) := unpair tail
      ⟨if detachmentMatches p q conclusion then conclusion else 0, rest⟩ := by
  simp only [finalClause, wim_push_push]
  simp [Stack.select, Stack.push, unpair_pair, detachmentMatches]

theorem finalClause_overflow {counter : Nat} (h : 1 < counter)
    (conclusion minor major : Nat) (stack : Stack) :
    finalClause counter conclusion minor major stack =
      ⟨if detachmentMatches minor major conclusion then conclusion else 0, stack.tail⟩ := by
  have hz : counter ≠ 0 := by omega
  have ho : counter ≠ 1 := by omega
  simp only [finalClause, ite_eq_right ho, wim_push_push]
  simp [hz, Stack.select, Stack.push, unpair_pair, detachmentMatches]

theorem step_detachment (p1 p2 p3 : Nat) (stack : Stack) :
    step ⟨16, p1, p2, p3⟩ stack =
      let (major, rest) := unpair stack.tail
      let conclusion := safety p1 p3
      some ⟨if detachmentMatches stack.top major conclusion then conclusion else 0, rest⟩ := by
  simp [step, finalClause_detachment, unpair_pair]

theorem step_overflow (cmd : Command) (stack : Stack) (h : 16 < cmd.opcode) :
    step cmd stack =
      let conclusion := safety cmd.param1 cmd.param3
      let minor := safety cmd.param2 cmd.param3
      some ⟨if detachmentMatches minor cmd.param3 conclusion then conclusion else 0,
            pair stack.top stack.tail⟩ := by
  have hl : ¬ cmd.opcode < 16 := by omega
  have hc : 1 < cmd.opcode - 15 := by omega
  simp [step, hl, finalClause_overflow hc]

theorem overflow_candidate_hit :
    checkCandidate (pack ⟨17, 1, 0, 12⟩ 0) ⟨0, 0⟩ = .hit ⟨1, 0⟩ := by
  simp only [checkCandidate, checkWithin, decode_pack]
  rw [step_overflow _ _ (by decide)]
  rfl

theorem detachmentMatches_iff {minor major conclusion : Formula} :
    detachmentMatches minor.encode major.encode conclusion.encode = true ↔
      major = .imp minor conclusion := by
  change ((Formula.imp minor conclusion).encode == major.encode) = true ↔ _
  rw [beq_iff_eq]
  exact ⟨fun h => (encode_injective h).symm, fun h => by rw [h]⟩

theorem native_detachment {n : Nat} {Ax : Classical.AxiomFamily} {Γ : List (Logic.SetTheory.Inductive.Formula n)}
    (ρ : Nat → Fin n) {minor major conclusion : Formula}
    (h : detachmentMatches minor.encode major.encode conclusion.encode = true)
    (dminor : Classical.Derivation Ax Γ (minor.lower ρ))
    (dmajor : Classical.Derivation Ax Γ (major.lower ρ)) :
    Nonempty (Classical.Derivation Ax Γ (conclusion.lower ρ)) := by
  have he := detachmentMatches_iff.mp h
  subst major
  exact ⟨.impE dmajor dminor⟩

end Silmaril.Computability.BusyBeaver.ZFC549.Checker.Proofs
