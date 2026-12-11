module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.Proofs
open Core
open scoped Shallow

variable {D : TypeModel} (isa : Bool) (M : Model (start isa).frag) (δ : TyEnv 1)

theorem carry_step : (origin isa .carry).denote ((defs isa).extend M) δ = carries δ := by
  funext f ⟨i,x⟩ b
  have hi := Fin.eq_zero i
  subst i
  cases isa <;> lem_rfl

theorem depends : Local ((args.table (D := D) δ).conj (carries δ)) (measure rank).rel := by
  rintro ⟨p,xs⟩ f g agree
  let b : Bool := xs (0 : Fin 1)
  let next : args.Input (D := D) δ := ⟨p, consArg true (fun i => i.elim0)⟩
  change (if b then p.2 else f next) = (if b then p.2 else g next)
  split
  · rfl
  · apply agree
    change 0 < (if b then 0 else 1)
    simp_all

theorem coarse (x y : (δ 0).carrier) (ne : x ≠ y) :
    ¬ ∃ r, WellFounded r ∧ Local (carries (D := D) δ) r := by
  rintro ⟨r,wf,h⟩
  classical
  let p : Key (sig .carry) δ := ⟨0, x⟩
  let f : Table (sig .carry) δ Id := fun _ _ => x
  let g : Table (sig .carry) δ Id := fun q _ => if q = p then y else x
  have agree (q) (lt : r q p) : f q = g q := by
    have other : q ≠ p := fun eq => wf.irrefl.irrefl p (eq ▸ lt)
    funext b
    simp [f, g, other]; rfl
  have k := congrFun (h p f g agree) false
  change x = (if p = p then y else x) at k
  exact ne (by simpa using k)

variable (η : TyEnv 0)

theorem guard_step : (origin isa .guardbit).denote ((defs isa).extend M) η =
    (group _).step (m := Id) ((defs isa).extend M) := by
  funext f ⟨i,x⟩
  have hi := Fin.eq_zero i
  subst i
  cases isa <;> lem_rfl

theorem blocked {F : Fragment} (N : Model F) :
    ¬ ∃ r, WellFounded r ∧ Local ((group F).step (δ := η) (m := Id) N) r := by
  rintro ⟨r,wf,h⟩
  let p : Key (sig .guardbit) η := ⟨0, false⟩
  let f : Table (sig .guardbit) η Id := fun q => q.2
  let g : Table (sig .guardbit) η Id := fun _ => true
  have agree (q) (lt : r q p) : f q = g q := by
    obtain ⟨i,b⟩ := q
    have hi := Fin.eq_zero i
    subst i
    cases b
    · exact (wf.irrefl.irrefl p lt).elim
    · rfl
  exact Bool.false_ne_true (h p f g agree)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.Proofs
