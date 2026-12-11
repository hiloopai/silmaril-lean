module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
import all Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example.Proofs
open Core Indreln.Binders
open scoped Shallow

private abbrev Γ := under (ctx sig) (domains live)
private abbrev Δ := (Γ.push .bool).push (.param 0)
private abbrev TermB := Term Data.fragment Δ .bool

private def call (i : Fin 2) : TermB :=
  let g : Term Data.fragment Δ (ctx sig i) := if i = 0 then .var 4 else .var 3
  .app (.app g (.bool true)) (.var 0)

private def check (i : Fin 2) : TermB :=
  if i = 0 then .app (.app (Data.fst (.arr (.param 0) .bool) .bool) (.var 2)) (.var 0)
  else .bool false

private def rhs (i : Fin 2) : Term Data.fragment Γ (ctx sig i) :=
  .lam (.lam (.app (.app (.app (Data.cond .bool) (.var 1)) (check i)) (call i)))

variable (isa extras : Bool) {T : TypeModel} (M : @Model T (previous isa extras).frag) (δ : TyEnv 1)

private theorem exactBody : ∀ i, (origin isa extras).code i = (rhs i).map (previous isa extras).data := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> cases isa <;> cases extras <;> lem_rfl

private theorem body_eq (f : @Table T _ _ members δ Id) (ds : Env δ (domains live)) :
    ∀ i, (rhs i).eval Data.model δ (extend (localValues sig live f ds) ds) = unfoldOnce δ f ⟨i, ds 0⟩ := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> lem_rfl

private theorem closes {F : Fragment} (N : @Model T F) (data : Hom Data.fragment F)
    (hd : N.reduct data = Data.model) (u : ∀ i, Term F Γ (ctx sig i)) (eq : ∀ i, u i = (rhs i).map data) :
    step (fun i => body sig i live (u i)) N δ = unfoldOnce δ := by
  funext f ⟨i, da⟩
  let ds : Env δ (domains live) := consArg da (fun j => j.elim0)
  have h := eval_close (S := sig) (p := ⟨C, []⟩) N δ i (u i) f ds
  have m := Term.eval_map data N δ (rhs i) (extend (localValues sig live f ds) ds)
  rw [hd, ← eq] at m
  exact h.trans (m.trans (body_eq δ f ds i))

public theorem step_eq (hd : M.reduct (previous isa extras).data = Data.model) :
    step (origin isa extras).bodies M δ = unfoldOnce δ :=
  closes δ M (previous isa extras).data hd (origin isa extras).code (exactBody isa extras)

public theorem unique (f : @Table T _ _ members δ Id) : unfoldOnce δ f = f ↔ f = answer δ := by
  have two (g : Table members δ Id) : unfoldOnce δ (unfoldOnce δ g) = answer δ := by
    funext ⟨i, a⟩
    revert i
    refine Fin.forall_fin_two.mpr ?_
    constructor <;> intro a <;> lem_rfl
  constructor
  · intro h
    have k := two f
    rwa [h, h] at k
  · intro h
    exact (congrArg (unfoldOnce δ) (h.trans (two f).symm)).trans ((two (unfoldOnce δ f)).trans h.symm)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example.Proofs
