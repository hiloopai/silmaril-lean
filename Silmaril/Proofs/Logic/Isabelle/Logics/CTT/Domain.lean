module

public import Silmaril.Logic.Isabelle.Logics.CTT.Domain

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Uniform

open Silmaril.Logic.Isabelle.Logics.CTT Silmaril.Logic.Isabelle.Logics.CTT.Uniform

variable (D : Domain) {w red : Bool} {k : Kind}

private theorem annotate_erase (e : Expr w k) : annotate D e.erase = annotate D e := by
  induction e <;> simp_all [annotate, Expr.erase]

private theorem annotate_idem (e : Expr w k) : annotate D (annotate D e) = annotate D e := by
  induction e <;> simp_all [annotate]

private theorem erased (e : Expr w k) : (annotate D e).erase = e.erase := by
  induction e <;> simp_all [annotate, Expr.erase]

private theorem erase_source_aux (e : Expr w k) (h : w = false) : HEq e.erase e := by
  induction e <;> subst_vars <;> simp_all [Expr.erase]

private theorem erase_source (e : Expr false k) : e.erase = e :=
  eq_of_heq (erase_source_aux e rfl)

theorem erase_restore (j : Judgment false) : (restore D j).erase = j := by
  have h : Expr.erase ∘ annotate D = (id : Ty false → Ty false) :=
    funext fun x => (erased D x).trans (erase_source x)
  cases j <;> simp [restore, Judgment.erase, erased, erase_source, List.map_map, h]

private theorem rename (e : Expr w k) (r : ℕ → ℕ) :
    annotate D (e.rename r) = (annotate D e).rename r := by
  induction e generalizing r <;> simp_all [annotate, Expr.rename, D.rename_closed]

private theorem lift (σ : ℕ → Term w) :
    annotate D ∘ Expr.liftSub σ = Expr.liftSub (annotate D ∘ σ) := by
  funext n
  cases n <;> simp [Expr.liftSub, annotate, rename]

private theorem sub (e : Expr w k) (σ : ℕ → Term w) :
    annotate D (e.subst σ) = (annotate D e).subst (annotate D ∘ σ) := by
  induction e <;> simp_all [Expr.subst, annotate, D.subst_closed, lift]

private theorem one (e : Expr w k) (a : Term w) :
    annotate D (e.one a) = (annotate D e).one (annotate D a) := by
  simp only [Expr.one, sub]
  congr 1
  funext n
  cases n <;> rfl

private theorem two (e : Expr w k) (a b : Term w) :
    annotate D (e.two a b) = (annotate D e).two (annotate D a) (annotate D b) := by
  simp only [Expr.two, sub]
  congr 1
  funext n
  match n with | 0 | 1 | _ + 2 => rfl

private theorem fibre (C : Ty w) (n : ℕ) (a : Term w) :
    annotate D (C.fibre n a) = (annotate D C).fibre n (annotate D a) := by
  simp only [Expr.fibre, sub]
  congr 1
  funext i
  cases i <;> rfl

private theorem fn (A : Ty w) (b : Term w) :
    annotate D (Expr.fn A b) = Expr.fn D.type (annotate D b) := by cases w <;> rfl

private theorem weaken (B : Ty w) (j : Judgment w) :
    restore D (j.weaken B) = (restore D j).weaken (annotate D B) := by
  cases j <;> simp [Judgment.weaken, restore, rename]

theorem restore_step {r ps j} (s : Step w red r ps j) (g : permits D r ps) :
    Step true red r (ps.map (restore D)) (restore D j) := by
  cases s
  case weak => rw [weaken]; exact .weak
  all_goals
    simp only [permits] at g
    simp only [List.map_cons, List.map_nil, restore, fn, one, two, fibre, rename, annotate, g]
    constructor
  assumption

theorem restore_permits {r ps j} (s : Step w red r ps j) (g : permits D r ps) :
    permits D r (ps.map (restore D)) := by
  cases s <;> simp [permits, restore, annotate, annotate_idem] at g ⊢ <;> assumption

theorem erase_permits {r ps j} (s : Step w red r ps j) (g : permits D r ps) :
    permits D r (ps.map Judgment.erase) := by
  cases s <;> simp_all [permits, Judgment.erase, Expr.erase, annotate_erase]

end Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Uniform
