module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe.Proofs
open Core Indreln.Binders
open scoped Shallow

private abbrev Γ := under (ctx sig) (domains live)
private abbrev Δ := (Γ.push .bool).push (.param 0)
private abbrev Θ := Δ.push (.param 1)

private def wide : Term Data.fragment Γ (ctx sig 0) :=
  let go : Term Data.fragment Θ (ctx sig 1) := .var 5
  let self : Term Data.fragment Θ (ctx sig 0) := .var 4
  .lam (.lam (.lam (.app (.app (.app (Data.cond .bool) (.var 2))
    (.app (.app go (.bool false)) (.var 1))) (.app (.app (.app self (.bool true)) (.var 1)) (.var 0)))))

private def narrow : Term Data.fragment Γ (ctx sig 1) :=
  let self : Term Data.fragment Δ (ctx sig 1) := .var 4
  let probe : Term Data.fragment Δ .bool := .app (.app (Data.fst (.arr (.param 0) .bool) .bool) (.var 2)) (.var 0)
  .lam (.lam (.app (.app (.app (Data.cond .bool) (.var 1)) probe) (.app (.app self (.bool true)) (.var 0))))

private def rhs : (i : Fin 2) → Term Data.fragment Γ (ctx sig i) := two wide narrow

variable (isa : Bool) {T : TypeModel} (M : @Model T (previous isa false).frag) (δ : TyEnv 2)

private theorem exactBody : ∀ i, (origin isa).code i = (rhs i).map (previous isa false).data := by
  refine two ?_ ?_ <;> cases isa <;> lem_rfl

private theorem body_eq (f : @Table T _ _ members δ Id) (ds : Env δ (domains live)) :
    ∀ i, (rhs i).eval Data.model δ (extend (localValues sig live f ds) ds) = unfoldOnce δ f ⟨i, ds 0⟩ := by
  refine two ?_ ?_ <;> lem_rfl

private theorem closes {F : Fragment} (N : @Model T F) (data : Hom Data.fragment F)
    (hd : N.reduct data = Data.model) (u : ∀ i, Term F Γ (ctx sig i)) (eq : ∀ i, u i = (rhs i).map data) :
    step (fun i => body sig i live (u i)) N δ = unfoldOnce δ := by
  funext f ⟨i, da⟩
  let ds : Env δ (domains live) := consArg da (fun j => j.elim0)
  have h := eval_close (S := sig) (p := ⟨A, []⟩) N δ i (u i) f ds
  have m := Term.eval_map data N δ (rhs i) (extend (localValues sig live f ds) ds)
  rw [hd, ← eq] at m
  exact h.trans (m.trans (body_eq δ f ds i))

public theorem step_eq (hd : M.reduct (previous isa false).data = Data.model) :
    step (origin isa).bodies M δ = unfoldOnce δ :=
  closes δ M (previous isa false).data hd (origin isa).code (exactBody isa)

public theorem unique (f : @Table T _ _ members δ Id) : unfoldOnce δ f = f ↔ f = answer δ := by
  have four (g : Table members δ Id) :
      unfoldOnce δ (unfoldOnce δ (unfoldOnce δ (unfoldOnce δ g))) = answer δ := by
    funext ⟨i, a⟩
    revert i
    refine two ?_ ?_ <;> intro a <;> funext b <;> cases b <;> lem_rfl
  constructor
  · intro h
    have k := four f
    rwa [h, h, h, h] at k
  · intro h
    exact (congrArg (unfoldOnce δ) (h.trans (four f).symm)).trans ((four (unfoldOnce δ f)).trans h.symm)

public theorem projects :
    (origin isa).Projects (members.model (@answer T)) candidate := by
  intro η
  refine two ?_ ?_ <;> intro ds
  · have h := schemes.lowered.at_instance (@candidate T) 0 η
    rw [eq_of_heq h]
    lem_rfl
  · have h := schemes.lowered.at_instance (@candidate T) 1 η
    rw [eq_of_heq h]
    lem_rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe.Proofs
