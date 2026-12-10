module

public import Silmaril.Logic.Isabelle.Logics.CTT.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CTT

variable {w red : Bool}

private theorem shape_rename (A : Ty w) (r : ℕ → ℕ) :
    shape (A.rename r) = shape A := by
  fun_induction shape A generalizing r <;> simp_all [shape, Expr.rename]

private theorem shape_subst (A : Ty w) (σ : ℕ → Term w) :
    shape (A.subst σ) = shape A := by
  fun_induction shape A generalizing σ <;> simp_all [shape, Expr.subst]

theorem shape_sound (w red : Bool) : (system w red).LocallySound shapeSat := by
  intro m r ps j hr hs
  cases hr
  case weak B j =>
    cases j <;> simp_all [Judgment.weaken, shapeSat, shape_rename]
  all_goals simp_all [shapeSat, shape, Expr.one, shape_subst]

theorem derive {H r ps j} (s : Step w red r ps j)
    (h : ∀ a ∈ ps, (system w red).derives H a) : (system w red).derives H j :=
  inferTree (D := system w red) s h

theorem numeral {Γ : List (Ty w)} (n : ℕ) :
    (system w red).derives [] (.elem Γ (Expr.num n) .nat) := by
  induction n with
  | zero => exact derive .NI0 (by simp)
  | succ n ih => exact derive .NISucc (by simpa using ih)

private abbrev D := (system false true).derives []
private abbrev z : Term false := .zero
private abbrev o : Term false := .succ z

/-- Under a local assumption in F, every two numerals are equal. -/
private theorem off_domain : D (.eqelem [] (.lam z) (.lam o) (.pi .empty .nat)) := by
  have h₀ := numeral (red := true) (w := false) (Γ := [.empty]) 0
  have h₁ := numeral (red := true) (w := false) (Γ := [.empty]) 1
  have hN : D (.form [.empty] .nat) := derive .NF (by simp)
  have he : D (.form [.empty] (.id .nat z o)) :=
    derive .EqF (by simp; exact ⟨hN, h₀, h₁⟩)
  have hv : D (.elem [.empty] (.var 0) .empty) := derive (.var (A := .empty)) (by simp)
  have hp : D (.elem [.empty] (.contr (.var 0)) (.id .nat z o)) :=
    derive .FE (by simpa using And.intro hv he)
  have h : D (.eqelem [.empty] z o .nat) :=
    derive (.EqE (p := .contr (.var 0))) (by simpa using hp)
  have hF : D (.form [] .empty) := derive .FF (by simp)
  exact derive .ProdIL (by simpa using And.intro hF h)

private theorem on_domain : D (.eqelem [] (.lam z) (.lam o) (.pi .nat .nat)) := by
  have hz : D (.elem [] (.lam z) (.pi .nat .nat)) :=
    derive .ProdI (by simp; exact ⟨derive .NF (by simp), numeral 0⟩)
  have hr : D (.reduce [] (.lam z) (.lam o)) :=
    derive (.redIfEqual (A := .pi .empty .nat)) (by simpa using off_domain)
  exact derive (.transRed (b := .lam z) rfl)
    (by simp; exact ⟨derive .reflElem (by simpa using hz), hr⟩)

private theorem trans {a b c : Term false} (h : D (.eqelem [] a b .nat))
    (g : D (.eqelem [] b c .nat)) : D (.eqelem [] a c .nat) :=
  derive (.transElem (b := b)) (by simpa using And.intro h g)

theorem zero_one : (system false true).derives [] (.eqelem [] .zero (.succ .zero) .nat) := by
  have h₀ : D (.elem [] z .nat) := numeral 0
  have a : D (.eqelem [] (.app (.lam z) z) z .nat) :=
    derive (.ProdC (A := .nat) (B := .nat) (b := z)) (by simp; exact ⟨h₀, numeral 0⟩)
  have b : D (.eqelem [] (.app (.lam o) z) o .nat) :=
    derive (.ProdC (A := .nat) (B := .nat) (b := o)) (by simp; exact ⟨h₀, numeral 1⟩)
  have c : D (.eqelem [] (.app (.lam z) z) (.app (.lam o) z) .nat) :=
    derive (.ProdEL (A := .nat) (B := .nat))
      (by simp; exact ⟨on_domain, derive .reflElem (by simpa using h₀)⟩)
  exact trans (derive .symElem (by simpa using a)) (trans c b)

theorem empty_inhabited : (system false true).derives [] (.elem [] .zero .empty) :=
  derive (.zeroNeSucc (a := z)) (by simp; exact ⟨numeral 0, zero_one⟩)

end Silmaril.Proofs.Logic.Isabelle.Logics.CTT
