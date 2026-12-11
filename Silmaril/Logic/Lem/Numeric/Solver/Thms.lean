module

public import Silmaril.Logic.Lem.Numeric.Thms
public import Silmaril.Logic.Lem.Numeric.Solver.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Solver

/-! # Polynomial entailment and checked inference of widths and factors -/

public section
namespace Silmaril.Logic.Lem.Numeric.Solver

open Core (NumExpr)

variable {n k l : Nat} {cs : List (Constraint k)}

/-- At any search budget, a nonnegative remainder certifies the
original inequality on every assignment satisfying the premises. -/
theorem remainder?_sound {a b : NumExpr k} {mode fuel p}
    (h : remainder? cs a b mode fuel = some p) :
    0 < p.scale ∧ nonneg p.poly ∧ Entails cs (.le a b) :=
  Proofs.remainder?_sound h

theorem sound {c : Constraint k} (h : proves cs c) : Entails cs c :=
  Proofs.sound h

/-- Check a proposed numeric instance in the caller's scope. -/
theorem instance_sound (s : Scheme n l) (σ : Fin l → NumExpr k)
    (h : (s.subst σ).ranges.all (proves cs)) (ν : Assignment k) (ok : Satisfies cs ν) :
    Satisfies s.ranges (fun i => (σ i).eval ν) :=
  (satisfies_subst _ _ _).mp (fun _ mem => sound (List.all_eq_true.mp h _ mem) ν ok)

/-- Pointwise existence and uniqueness, even among assignments not given by polynomials. -/
theorem solve?_unique {eqs : Equations l k} {σ : Fin l → NumExpr k} (h : solve? cs eqs = some σ)
    (ν : Assignment k) (ok : Satisfies cs ν) (μ : Assignment l) :
    Solves eqs μ ν ↔ μ = fun i => (σ i).eval ν :=
  Proofs.solve?_unique h ν ok μ

theorem compatible_sound {a b : Ty n k} (h : compatible cs a b)
    (ν : Assignment k) (ok : Satisfies cs ν) : a.erase ν = b.erase ν :=
  Proofs.compatible_sound h ν ok

theorem width?_sound {a b w : NumExpr k} {hint : Option (NumExpr k)}
    (h : width? cs a b hint = some w) : Entails cs (.eq (.add a w) b) :=
  Proofs.width?_sound h

theorem width?_unique {a b w : NumExpr k} {hint : Option (NumExpr k)}
    (h : width? cs a b hint = some w) (ν : Assignment k) (ok : Satisfies cs ν) (v : Nat) :
    a.eval ν + v = b.eval ν ↔ v = w.eval ν := by
  have e : a.eval ν + w.eval ν = b.eval ν := width?_sound h ν ok
  omega

theorem factor?_sound {s w q : NumExpr k} (h : factor? cs s w = some q) :
    Entails cs (.le (.lit 1) s) ∧ Entails cs (.eq (.mul s q) w) :=
  Proofs.factor?_sound h

/-- Even a count supplied outside the expression language must agree. -/
theorem factor?_unique {s w q : NumExpr k} (h : factor? cs s w = some q)
    (ν : Assignment k) (ok : Satisfies cs ν) (v : Nat) :
    s.eval ν * v = w.eval ν ↔ v = q.eval ν := by
  have pos : 0 < s.eval ν := (factor?_sound h).1 ν ok
  have eq : s.eval ν * q.eval ν = w.eval ν := (factor?_sound h).2 ν ok
  exact ⟨fun hv => Nat.mul_left_cancel pos (hv.trans eq.symm), fun hv => hv.symm ▸ eq⟩

/-- One admitted assignment with a zero stride or an inexact product
prevents inferring a count by division in the entire scope. -/
theorem factor?_none {s w : NumExpr k} (ν : Assignment k) (ok : Satisfies cs ν)
    (bad : s.eval ν = 0 ∨ ¬ s.eval ν ∣ w.eval ν) : factor? cs s w = none := by
  cases h : factor? cs s w with
  | none => rfl
  | some q => exact (bad.elim (Nat.ne_of_gt ((factor?_sound h).1 ν ok))
      (fun e => e ⟨q.eval ν, ((factor?_sound h).2 ν ok).symm⟩)).elim

end Silmaril.Logic.Lem.Numeric.Solver
