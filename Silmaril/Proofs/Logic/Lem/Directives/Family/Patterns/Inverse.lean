module

public import Silmaril.Logic.Lem.Directives.Family.Patterns.Defs
public import Silmaril.Logic.Lem.Directives.Family.Semantics

public section
namespace Silmaril.Logic.Lem.Directives.Family.Checked.Proofs
open Core
open Reconstruction.Expression (Lookup)

variable {n d : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target} {Γ : Ctx n d}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) (i : Fin q.paths.length) {r : Ty n}
    {D : TypeModel} (M : Model G) (δ : TyEnv n) (ρ : Env δ Γ) (x : Term G Γ (q.atTypes σ).carrier)

theorem tag_iff (ok : q.Realizes σ (M.reduct f) δ .bool) :
    (q.tag σ has f i x).eval M δ ρ = true ↔ ∃ xs, q.make σ (M.reduct f) δ ⟨i, xs⟩ = x.eval M δ ρ := by
  unfold tag
  erw [q.case_iff σ has f _ _ _ M δ ρ ok]
  constructor
  · rintro (⟨⟨j, vs⟩, hx, hit⟩ | ⟨_, _, miss⟩)
    · erw [Layout.applyBranch, Classes.eval_abstractArgs] at hit
      have e : j = i := of_decide_eq_true hit.symm
      subst j
      exact ⟨vs, hx⟩
    · exact (Bool.false_ne_true miss.symm).elim
  · rintro ⟨xs, h⟩
    refine .inl ⟨⟨i, xs⟩, h, ?_⟩
    erw [Layout.applyBranch, Classes.eval_abstractArgs]
    exact (decide_eq_true rfl).symm

theorem select_hit (ok : q.Realizes σ (M.reduct f) δ r)
    (pack : Pattern.Closed G ((q.atTypes σ).branch r i)) (miss : Term G Γ r)
    {xs} (hx : q.make σ (M.reduct f) δ ⟨i, xs⟩ = x.eval M δ ρ) :
    (q.select σ has f i pack x miss).eval M δ ρ = Curried.uncurry δ _ r (pack.value M δ) xs := by
  unfold select
  apply (q.case_iff σ has f _ _ _ M δ ρ ok _).mpr
  refine .inl ⟨⟨i, xs⟩, hx, ?_⟩
  simp only [Layout.applyBranch]
  erw [dite_eq_left rfl, Indreln.Binders.eval_rename]
  have empty : Indreln.Binders.Ren.pull (Γ := Fin.elim0) (fun u => u.elim0) ρ = (fun u => u.elim0) :=
    funext fun u => u.elim0
  erw [empty]
  rfl

theorem literal_iff (ok : q.Realizes σ (M.reduct f) δ .bool) (h : (q.atTypes σ).count i = 0) :
    (q.tag σ has f i x).eval M δ ρ = true ↔ x.eval M δ ρ = (q.literal σ f i h).value M δ := by
  rw [tag_iff q σ has f i M δ ρ x ok]
  have val (xs : Curried.Args δ ((q.atTypes σ).fields i)) :
      (q.literal σ f i h).value M δ = q.make σ (M.reduct f) δ ⟨i, xs⟩ := by
    erw [literal, Term.value, Term.eval_apps, Term.eval_map]
    exact congrArg (Curried.uncurry δ _ _ _) (funext fun j => (j.cast h).elim0)
  exact ⟨fun ⟨xs, hx⟩ => hx.symm.trans (val xs).symm, fun hx =>
    ⟨fun j => (j.cast h).elim0, (val _).symm.trans hx.symm⟩⟩

theorem view_iff (test : q.Realizes σ (M.reduct f) δ .bool) (ok : q.Realizes σ (M.reduct f) δ r)
    (pack : Pattern.Closed G ((q.atTypes σ).branch r i)) (build : Pattern.Closed G (.arr r (q.atTypes σ).carrier))
    (onto : Function.Surjective (Curried.uncurry δ _ r (pack.value M δ)))
    (mk : ∀ xs, build.value M δ (Curried.uncurry δ _ r (pack.value M δ) xs) = q.make σ (M.reduct f) δ ⟨i, xs⟩)
    (miss : Term G Γ r) (y : Val δ r) :
    x.eval M δ ρ = build.value M δ y ↔
      (q.tag σ has f i x).eval M δ ρ = true ∧ (q.select σ has f i pack x miss).eval M δ ρ = y := by
  rw [tag_iff q σ has f i M δ ρ x test]
  constructor
  · intro hx
    obtain ⟨xs, rfl⟩ := onto y
    have hit := (mk xs).symm.trans hx.symm
    exact ⟨⟨xs, hit⟩, select_hit q σ has f i M δ ρ x ok pack miss hit⟩
  · rintro ⟨⟨xs, hit⟩, rfl⟩
    rw [select_hit q σ has f i M δ ρ x ok pack miss hit, mk]
    exact hit.symm

end Silmaril.Logic.Lem.Directives.Family.Checked.Proofs
