module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Proofs
open Core
open scoped Shallow
variable {D : TypeModel} (isa cycle : Bool) (δ : TyEnv 2)

private theorem slots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem no_shared (as : List String) (R : Signature as.length 3) :
    ¬ Nonempty (Origin (previous isa) (scope isa cycle) as xs R) := by
  rintro ⟨o⟩
  have spec (i : Fin 3) : (scope isa cycle).pending.lookup (xs.get i) = some (exports.sig i) := by
    rcases slots i with rfl | rfl | rfl <;> cases isa <;> cases cycle <;> lem_rfl
  have h (i) := congrArg Elaboration.Signature.params ((o.spec i).pending (spec i))
  exact List.cons_ne_nil _ _ ((h 0).symm.trans (h 2))

theorem applied (M : Model (start isa).frag) :
    (origin isa cycle).denote ((defs isa).extend M) δ = (group cycle _).step (m := Id) ((defs isa).extend M) := by
  funext f ⟨i,b⟩
  rcases slots i with rfl | rfl | rfl <;> cases b <;> cases isa <;> cases cycle <;> lem_rfl

variable {F : Fragment} (M : Model F)

theorem bounded (x : Key sig δ) :
    (group false F).eval M δ 3 x = some (table exports.instances (candidate false) δ x) := by
  obtain ⟨i,b⟩ := x
  rcases slots i with rfl | rfl | rfl <;> cases b <;> lem_rfl

theorem solves (extra : Bool) :
    (group true F).Solves M (table exports.instances (candidate extra) δ) := by
  funext ⟨i,b⟩
  rcases slots i with rfl | rfl | rfl <;> cases b <;> cases extra <;> lem_rfl

theorem inconsistent_choices :
    ∃ t : ∀ δ, Table sig δ Id, (∀ δ, (group true F).Solves M (t δ)) ∧
      ¬ ∃ v, table exports.instances v = t := by
  classical
  let extra (δ : TyEnv 2) := if Subsingleton (δ 0).carrier then false else true
  let t (δ : TyEnv 2) := table (D := D) exports.instances (candidate (extra δ)) δ
  refine ⟨t, fun δ => solves δ M (extra δ), ?_⟩
  intro hit
  let u : TyEnv 2 := fun _ => ⟨Unit, ()⟩
  let b : TyEnv 2 := fun _ => ⟨Bool, false⟩
  have eq := (realizes_iff exports t).mp hit 2 u b (funext fun (j : Fin 0) => j.elim0)
  have stop : extra u = extra b := congrFun (eq_of_heq eq) false
  have yes : Subsingleton (u 0).carrier := inferInstanceAs (Subsingleton Unit)
  have no : ¬ Subsingleton (b 0).carrier := fun h => Bool.false_ne_true (h.elim false true)
  simp only [extra, ite_eq_left yes, ite_eq_right no, Bool.false_eq_true] at stop

theorem missing (depth : Nat) : (group true F).eval M δ depth ⟨2,false⟩ = none := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change ((group true F).eval M δ depth ⟨2,false⟩ >>= some) = none
    rw [ih]; rfl

theorem domain (i : Fin 3) (b : Bool) : ((group true F).denote M δ ⟨i,b⟩).Dom ↔ b = true ∨ i = 1 := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨k,h⟩ := ((group true F).mem_denote_iff M δ _ _).mp hv
    cases b
    · rcases slots i with rfl | rfl | rfl
      · cases k with
        | zero => cases h
        | succ k =>
          change ((group true F).eval M δ k ⟨2,false⟩ >>= _) = some v at h
          rw [missing] at h; cases h
      · exact .inr rfl
      · rw [missing] at h; cases h
    · exact .inl rfl
  · intro h
    refine ⟨table exports.instances (candidate false) δ ⟨i,b⟩, ((group true F).mem_denote_iff M δ _ _).mpr ⟨2, ?_⟩⟩
    rcases h with rfl | rfl
    · rcases slots i with rfl | rfl | rfl <;> rfl
    · cases b <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Proofs
