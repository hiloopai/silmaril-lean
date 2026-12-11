module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.Proofs
open Core Indreln.Binders
open scoped Shallow

private abbrev Γ := under (ctx sig) p.domains
private abbrev Δ := ((Γ.push .bool).push (.param 0)).push (.param 1)
private abbrev TermB := Term Data.fragment Δ .bool

private def call (i : Fin 2) : TermB :=
  let g : Term Data.fragment Δ (ctx sig i) := if i = 0 then .var 6 else .var 5
  .app (.app (.app g (.bool true)) (.var 1)) (.var 0)

private def probe (i : Fin 2) : TermB :=
  if i = 0 then .app (.app (Data.fst (.arr (.param 0) .bool) .bool) (.var 4)) (.var 1)
  else .app (.app (Data.fst (.arr (.param 1) .bool) .bool) (.var 3)) (.var 0)

private def body (i : Fin 2) : Term Data.fragment Γ (ctx sig i) :=
  .lam (.lam (.lam (.app (.app (.app (Data.cond .bool) (.var 2)) (probe i)) (call i))))

variable (isa : Bool) {T : TypeModel} (M : @Model T (previous isa).frag) (δ : TyEnv 2)

private theorem exactBody : ∀ i, ((origin isa).clause i).code = (body i).map (previous isa).data := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> cases isa <;> lem_rfl

private theorem body_eq (f : @Table T _ _ members δ Id) (ds : Env δ p.domains) :
    ∀ i, (body i).eval Data.model δ (extend (locals sig p f ds) ds) = unfoldOnce δ f ⟨i, ds 0⟩ (ds 1) := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> lem_rfl

private theorem closes {F : Fragment} (N : @Model T F) (data : Hom Data.fragment F)
    (hd : N.reduct data = Data.model) (u : ∀ i, Term F Γ (ctx sig i)) (eq : ∀ i, u i = (body i).map data) :
    step (fun i => close sig p i (u i)) N δ = unfoldOnce δ := by
  funext f ⟨i, da⟩ db
  let ds : Env δ p.domains := consArg da (consArg db (fun j => j.elim0))
  have h := eval_close (S := sig) (p := p) N δ i (u i) f ds
  have m := Term.eval_map data N δ (body i) (extend (locals sig p f ds) ds)
  rw [hd, ← eq] at m
  exact h.trans (m.trans (body_eq δ f ds i))

public theorem step_eq (hd : M.reduct (previous isa).data = Data.model) :
    step (origin isa).bodies M δ = unfoldOnce δ :=
  closes δ M (previous isa).data hd (fun i => ((origin isa).clause i).code) (exactBody isa)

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

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.Proofs
