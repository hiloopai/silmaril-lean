module

public import Silmaril.Semantics.PGA.Defs
public import Silmaril.Semantics.ITree.Thms

public section

namespace Silmaril.Proofs.Semantics.PGA

open Silmaril.Semantics.PGA
open Silmaril.Elgot
open Silmaril.Elgot.ITree (Tree vis diverge vis_bind)

variable {A : Type}

theorem seq_assoc (x y z : Seq A) : (x.seq y).seq z = x.seq (y.seq z) := by
  cases x with
  | infinite xs => rfl
  | finite xs =>
    cases y with
    | infinite ys => rfl
    | finite ys =>
      cases z with
      | finite zs => simp [Semantics.PGA.Seq.seq, List.append_assoc]
      | infinite zs =>
        simp only [Semantics.PGA.Seq.seq, Seq.infinite.injEq]
        funext i
        simp only [List.length_append, List.getElem?_append]
        by_cases h₁ : i < xs.length
        · rw [ite_eq_left (show i < xs.length + ys.length by omega), ite_eq_left h₁,
            ite_eq_left h₁]
        · by_cases h₂ : i < xs.length + ys.length
          · rw [ite_eq_left h₂, ite_eq_right h₁, ite_eq_right h₁,
              ite_eq_left (show i - xs.length < ys.length by omega)]
          · rw [ite_eq_right h₂, ite_eq_right h₁,
              ite_eq_right (show ¬ i - xs.length < ys.length by omega)]
            congr 1
            omega

private def copies (xs : List (Prim A)) : Nat → List (Prim A)
  | 0 => []
  | n + 1 => xs ++ copies xs n

private theorem power_finite (xs : List (Prim A)) (n : Nat) :
    (Seq.finite xs).power n = .finite (copies xs n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Seq.power, ih, Semantics.PGA.Seq.seq, copies]

private theorem copies_length (xs : List (Prim A)) (n : Nat) :
    (copies xs n).length = n * xs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

private theorem copies_get (xs : List (Prim A)) (n i : Nat) (h : i < (copies xs n).length) :
    (copies xs n)[i]? = xs[i % xs.length]? := by
  induction n generalizing i with
  | zero => simp [copies] at h
  | succ n ih =>
    rw [copies, List.getElem?_append]
    by_cases hi : i < xs.length
    · simp [hi, Nat.mod_eq_of_lt hi]
    · rw [ite_eq_right hi, ih _ (by simp [copies] at h; omega)]
      congr 1
      have eq : i - xs.length + xs.length = i := by omega
      rw [← Nat.add_mod_right, eq]

theorem power_rep (x : Seq A) (n : Nat) (hn : 0 < n) : (x.power n).rep = x.rep := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  cases x with
  | infinite xs => rfl
  | finite xs =>
    rw [power_finite]
    cases xs with
    | nil =>
      have h : copies ([] : List (Prim A)) (n + 1) = [] := by
        apply List.length_eq_zero_iff.mp
        simp [copies_length]
      rw [h]
    | cons a xs =>
      change Seq.infinite (period (copies (a :: xs) (n + 1))) = Seq.infinite (period (a :: xs))
      congr 1
      funext i
      unfold period
      rw [copies_get _ _ _ (Nat.mod_lt _ (by simp [copies]))]
      rw [copies_length, Nat.mod_mul_left_mod]

theorem rep_seq (x y : Seq A) : x.rep.seq y = x.rep := by
  cases x with
  | infinite xs => rfl
  | finite xs => cases xs <;> rfl

private theorem period_rotate (xs ys : List (Prim A)) (i : Nat) :
    period (xs ++ ys) (xs.length + i) = period (ys ++ xs) i := by
  unfold period
  simp only [List.length_append]
  rw [Nat.add_comm ys.length xs.length]
  let len := xs.length + ys.length
  change (xs ++ ys)[(xs.length + i) % len]?.getD _ = (ys ++ xs)[i % len]?.getD _
  by_cases hz : len = 0
  · have hx : xs = [] := List.length_eq_zero_iff.mp (by dsimp [len] at hz; omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by dsimp [len] at hz; omega)
    simp [hx, hy]
  · have bound : i % len < len := Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
    rw [← Nat.add_mod_mod]
    by_cases h : i % len < ys.length
    · have lt : xs.length + i % len < len := by dsimp [len] at *; omega
      rw [Nat.mod_eq_of_lt lt, List.getElem?_append, List.getElem?_append]
      simp only [h, ite_eq_left, ite_eq_right (show ¬ xs.length + i % len < xs.length by omega),
        Nat.add_sub_cancel_left]
    · have eq : xs.length + i % len = (i % len - ys.length) + len := by dsimp [len] at *; omega
      have lt : i % len - ys.length < xs.length := by dsimp [len] at *; omega
      rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (show i % len - ys.length < len by
        dsimp [len] at *; omega), List.getElem?_append, List.getElem?_append]
      simp [lt, h]

theorem seq_rep_rotate (x y : Seq A) : (x.seq y).rep = x.seq (y.seq x).rep := by
  cases x with
  | infinite xs => rfl
  | finite xs =>
    cases y with
    | infinite ys => rfl
    | finite ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil => rfl
        | cons y ys => simp [Semantics.PGA.Seq.seq, Seq.rep]
      | cons x xs =>
        have hn : ys ++ x :: xs ≠ [] := by simp
        cases heq : ys ++ x :: xs with
        | nil => exact (hn heq).elim
        | cons z zs =>
          simp only [Semantics.PGA.Seq.seq, List.cons_append, heq, Seq.rep, Seq.infinite.injEq]
          funext i
          by_cases hi : i < (x :: xs).length
          · simp only [ite_eq_left hi]
            have lt : i < ((x :: xs) ++ ys).length := by simp only [List.length_append]; omega
            change period ((x :: xs) ++ ys) i = _
            simp only [period, Nat.mod_eq_of_lt lt, List.getElem?_append, ite_eq_left hi]
          · simp only [ite_eq_right hi]
            have eq : (x :: xs).length + (i - (x :: xs).length) = i := by omega
            simpa only [List.cons_append, heq, eq] using
              period_rotate (x :: xs) ys (i - (x :: xs).length)

theorem unfold_extract (prog : Seq A) (pc : Nat) :
    extractAt prog pc = body prog pc >>= Sum.elim pure (extractAt prog) :=
  congrFun (LawfulElgotMonad.fixpoint (body prog)) pc

theorem extract_zero (prog : Seq A) (pc : Nat) (h : prog.at pc = .jump 0) :
    extractAt prog pc = diverge := by
  let f : PUnit → Tree (BoolEvent A) (PUnit ⊕ PUnit) := fun _ => pure (.inr ())
  have eq := congrFun (LawfulElgotMonad.uniformity f (body prog) (fun _ => pc)
    (by funext a; simp [f, Bind.kleisliRight, liftPure, body, h])) ()
  simpa [f, Bind.kleisliRight, liftPure, extractAt] using eq.symm

theorem extract_halt (prog : Seq A) (pc : Nat) (h : prog.at pc = .halt) :
    extractAt prog pc = pure () := by rw [unfold_extract]; simp [body, h]

theorem extract_jump (prog : Seq A) (pc k : Nat) (h : prog.at pc = .jump (k + 1)) :
    extractAt prog pc = extractAt prog (pc + (k + 1)) := by
  rw [unfold_extract prog pc]; simp [body, h]

theorem extract_basic (prog : Seq A) (pc : Nat) (a : A) (h : prog.at pc = .basic a) :
    extractAt prog pc = vis (.action a) (fun _ => extractAt prog (pc + 1)) := by
  rw [unfold_extract]; simp [body, h]

theorem extract_pos (prog : Seq A) (pc : Nat) (a : A) (h : prog.at pc = .posTest a) :
    extractAt prog pc = vis (.action a) (fun b => extractAt prog (pc + if b then 1 else 2)) := by
  rw [unfold_extract]; simp [body, h]

theorem extract_neg (prog : Seq A) (pc : Nat) (a : A) (h : prog.at pc = .negTest a) :
    extractAt prog pc = vis (.action a) (fun b => extractAt prog (pc + if b then 2 else 1)) := by
  rw [unfold_extract]; simp [body, h]

end Silmaril.Proofs.Semantics.PGA
