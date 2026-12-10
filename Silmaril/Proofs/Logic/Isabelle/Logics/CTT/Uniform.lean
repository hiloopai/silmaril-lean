module

public import Silmaril.Logic.Isabelle.Logics.CTT.Uniform
public import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Native

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Uniform

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CTT
open Silmaril.Logic.Isabelle.Logics.CTT.Uniform

variable (D : Domain) (red : Bool)

private theorem step {r ps j} (s : Step false red r ps j) (g : permits D r ps)
    (h : ∀ a ∈ ps, (Uniform.system D false red).derives [] a) :
    (Uniform.system D false red).derives [] j :=
  inferTree (D := Uniform.system D false red) (r := r) ⟨s, g⟩ h

private theorem num (n : ℕ) :
    (Uniform.system D false red).derives [] (.elem [] (Expr.num n) .nat) := by
  induction n with
  | zero => exact step D red .NI0 trivial (by simp)
  | succ _ h => exact step D red .NISucc trivial (by simpa using h)

private theorem annotate_num (n : ℕ) :
    annotate D (Expr.num (w := false) n) = Expr.num n := by
  induction n <;> simp_all [Expr.num, annotate]

theorem num_iff (n m : ℕ) :
    Uniform.proves D false red [] (.eqelem [] (Expr.num n) (Expr.num m) .nat) ↔ n = m := by
  constructor
  · intro h
    apply (Silmaril.Proofs.Logic.Isabelle.Logics.CTT.num_iff red n m).1
    simpa [restore, annotate, annotate_num] using annotated_proof D red h
  · rintro rfl
    exact (Ground.derives_iff ..).1 (step D red .reflElem trivial (by simpa using num D red n))

theorem proof_num (n m : ℕ) :
    Uniform.proves D false red [] (.elem [] .eq (.id .nat (Expr.num n) (Expr.num m))) ↔ n = m := by
  rw [← num_iff D red n m]
  constructor
  · intro h
    exact (Ground.derives_iff ..).1 (step D red (.EqE (p := .eq)) trivial
      (by simp; exact (Ground.derives_iff ..).2 h))
  · intro h
    exact (Ground.derives_iff ..).1 (step D red .EqI trivial
      (by simp; exact (Ground.derives_iff ..).2 h))

/-- The parameter occurs in both components of the dependent type. -/
theorem diagonal : Uniform.proves naturals false true []
    (.elem [] (.lam (.pair (.var 0) .eq)) (.pi .nat (.sigma .nat (.id .nat (.var 1) (.var 0))))) := by
  let S := Uniform.system naturals false true
  have x : S.derives [] (.elem [.nat] (.var 0) .nat) :=
    step naturals true (.var (A := .nat)) trivial (by simp)
  have e : S.derives [] (.eqelem [.nat] (.var 0) (.var 0) .nat) :=
    step naturals true .reflElem trivial (by simpa using x)
  have q : S.derives [] (.elem [.nat] .eq (.id .nat (.var 0) (.var 0))) :=
    step naturals true .EqI trivial (by simpa using e)
  have p : S.derives [] (.elem [.nat] (.pair (.var 0) .eq) (.sigma .nat (.id .nat (.var 1) (.var 0)))) :=
    step naturals true .SumI trivial (by simp; exact ⟨x, q⟩)
  have n : S.derives [] (.form [] .nat) := step naturals true .NF trivial (by simp)
  exact (Ground.derives_iff ..).1 (step naturals true .ProdI rfl (by simp; exact ⟨n, p⟩))

end Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Uniform
