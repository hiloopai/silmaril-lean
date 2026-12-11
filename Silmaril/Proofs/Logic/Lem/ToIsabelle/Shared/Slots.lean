module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Defs

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared.Proofs
open Core Lem.ToHOL
open Standard.VerifiedTargets.Emitted (Instances)

variable {F : Fragment} {D : TypeModel} {l : Layout 0}

theorem monomorphic {rs : List (Ref F 0)} (h : ∀ r ∈ rs, r.scheme.arity = 0) : Separated D rs := by
  rintro ⟨s, c, args⟩ hr ⟨t, d, args'⟩ _ e
  have ar : s.arity = 0 := h _ hr
  have eq : s = t := congrArg Sigma.fst e
  subst t
  have sym : c = d := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj e).2)
  subst d
  have same : args = args' := funext (fun i => (ar ▸ i : Fin 0).elim0)
  subst args'
  rfl

variable (M : @Model D F) (v : Instances D F)

theorem fill_hit {rs : List (Ref F 0)} (sep : Separated D rs) {r} (hr : r ∈ rs) :
    fill M v rs (address D r) = atAddress v r := by
  classical
  induction rs with
  | nil => cases hr
  | cons a rs ih =>
    change Function.update (fill M v rs) (address D a) (atAddress v a) (address D r) = _
    by_cases h : address D r = address D a
    · cases sep hr (List.mem_cons_self ..) h
      exact Function.update_self ..
    · rw [Function.update_of_ne h]
      exact ih (sep.mono (fun _ hx => List.mem_cons_of_mem _ hx))
        ((List.mem_cons.mp hr).resolve_left (fun e => h (congrArg _ e)))

theorem fill_miss (rs : List (Ref F 0)) (k : Address F) (h : ∀ r ∈ rs, k ≠ address D r) :
    fill M v rs k = M k.1 k.2.1 k.2.2 := by
  classical
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    change Function.update (fill M v rs) (address D a) (atAddress v a) k = _
    rw [Function.update_of_ne (h a (List.mem_cons_self ..))]
    exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr))

end Silmaril.Logic.Lem.ToIsabelle.Shared.Proofs
