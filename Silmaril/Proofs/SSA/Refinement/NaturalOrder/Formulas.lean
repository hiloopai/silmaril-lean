module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shares

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Machine
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

private theorem emp_only {f : Std.Body A} (h : emp ∈ f.sem) (q : Resources A) (hq : q ∈ f.sem) :
    q = emp :=
  f.precise q q emp hq h ⟨_, join_comm (join_emp _)⟩ ⟨_, join_emp _⟩

private theorem left_emp {f g : Std.Body A} (h : emp ∈ f.sem) :
    (f.star g).sem = g.sem := by
  ext q
  constructor
  · rintro ⟨u, v, hu, hv, hj⟩
    have eq := emp_only h _ hu
    subst u
    rwa [join_func hj (join_comm (join_emp v))]
  · exact fun hq => ⟨emp, q, h, hq, join_comm (join_emp q)⟩

private theorem right_emp {f g : Std.Body A} (h : emp ∈ g.sem) :
    (f.star g).sem = f.sem := by
  ext q
  constructor
  · rintro ⟨u, v, hu, hv, hj⟩
    have eq := emp_only h _ hv
    subst v
    rwa [join_func hj (join_emp u)]
  · exact fun hq => ⟨q, emp, hq, h, join_emp q⟩

/-- On a singleton the standard grammar can specify one value or all values. -/
theorem singleton_or_wildcard {F : Std.Fml A} {x : Val A} (hx : part l x ∈ sem F) :
    sem F = {part l x} ∨ sem F = sem (occupied l) := by
  suffices h : ∀ f : Std.Body A, part l x ∈ f.sem →
      f.sem = {part l x} ∨ f.sem = sem (occupied l) from h F.body hx
  intro f
  induction f with
  | emp | pt | lock | hdl => exact fun h => .inl (congrArg (fun p => ({p} : Set (Resources A))) h.symm)
  | ptAny i =>
    rintro ⟨v, h⟩
    have e := congrArg (fun p : Resources A => p.1.dom) h
    have eq : l = i := Finset.singleton_inj.mp e
    subst i
    exact .inr rfl
  | star f g ih ih' =>
    rintro ⟨p, q, hp, hq, hj⟩
    rcases sub_cell hj with he | he
    · subst p
      rw [left_emp (g := g) hp]
      rw [join_func (join_comm (join_emp q)) hj] at hq
      exact ih' hq
    · subst p
      have eq := join_cancel (join_comm hj) (join_comm (join_emp _))
      subst q
      rw [right_emp hq]
      exact ih hp

/-- Standard formulas have no intermediate range restriction on a
singleton. Any two distinct accepted values force the wildcard. -/
theorem wildcard {F : Std.Fml A} {x y : Val A} (hne : x ≠ y)
    (hx : part l x ∈ sem F) (hy : part l y ∈ sem F) : sem F = sem (occupied l) := by
  have hn : part l x ≠ part l y := by
    intro e
    have eq := congrArg (fun p : Resources A => p.1.val l) e
    exact hne (by simpa [part, Std.statePart, Heap.single_val] using eq)
  rcases singleton_or_wildcard hx with eq | eq
  · rw [eq] at hy
    exact (hn (Set.mem_singleton_iff.mp hy).symm).elim
  · exact eq

end SSA.Refinement.NaturalOrder.N8.Proofs
