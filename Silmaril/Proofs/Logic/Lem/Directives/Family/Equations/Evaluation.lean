module

public import Silmaril.Logic.Lem.Directives.Family.Equations.Defs
public import Silmaril.Logic.Lem.Directives.Family.Semantics
public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Family.Checked.Proofs
open Core Indreln.Binders
open Reconstruction.Expression (Lookup)
open Development.Target (EquationCompiler)
open Silmaril.Inst (Comorphism)

variable {n : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) (r : Ty n)

theorem hit_iff {D : TypeModel} (M : Model G) (δ : TyEnv n) :
    let l := q.atTypes σ
    (∀ i ρ, (l.hitLeft r i ((q.ctor σ i).map f) ((q.elim σ has r).map f)).eval M δ ρ =
      (l.hitRight r i).eval M δ ρ) ↔
    l.OnConstructors δ (q.make σ (M.reduct f) δ) ((q.elim σ has r).value (M.reduct f) δ) := by
  intro l
  have row (i : Fin q.paths.length) (ρ : Env δ (l.hitCtx r i)) :
      let args := (inner _ _).pull ρ
      let env := (outer (Ctx.push (l.branch r) r) (l.fields i)).pull ρ
      ((l.hitLeft r i ((q.ctor σ i).map f) ((q.elim σ has r).map f)).eval M δ ρ =
        (l.hitRight r i).eval M δ ρ) ↔
        l.run δ ((q.elim σ has r).value (M.reduct f) δ) (q.make σ (M.reduct f) δ ⟨i, args⟩)
           (fun j => env j.succ) (fun _ => env 0) = l.applyBranch δ (fun j => env j.succ) ⟨i, args⟩ := by
    have empty : Ren.pull (Γ := Fin.elim0) (fun j => j.elim0) ρ = (fun j => j.elim0) :=
      funext fun j => j.elim0
    have cb j : (l.callback r i j).eval M δ ρ = (outer _ _).pull ρ j.succ :=
      eval_rename M δ (.var j.succ) (outer (Ctx.push (l.branch r) r) _) ρ
    have deflt : (l.defaultArg r i).eval M δ ρ = (outer _ _).pull ρ 0 :=
      eval_rename M δ (.var 0) (outer (Ctx.push (l.branch r) r) _) ρ
    erw [Layout.hitRight, Term.eval_apps, cb i]
    simp only [Layout.hitLeft, Layout.eval_call, Term.eval_apps,
      cb, Layout.fieldArg, deflt, eval_rename, Term.eval, empty, Term.value,
      Term.eval_map, Layout.applyBranch, make]
    rfl
  constructor
  · rintro h ⟨i, xs⟩ bs alt
    let v := if h : l.exhaustive = false then alt h else l.applyBranch δ bs ⟨i, xs⟩
    have e : alt = (fun _ => v) := funext fun no => (dite_eq_left no).symm
    let env := Env.push (Γ := l.branch r) bs v
    have hr := (row i (extend env xs)).mp (h i _)
    rw [pull_inner, pull_outer] at hr
    rw [e]
    exact hr
  · exact fun h i ρ => (row i ρ).mpr (h ..)

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

theorem hits_iff (E : EquationCompiler c) (X : B.Mod (c.sig G)) :
    let A := (c.mod G X).reduct f
    letI := A.types
    (∀ row ∈ q.hits σ has f r E.emit, (B.I.obj (c.sig G)).Sat X row.2) ↔
      ∀ δ, (q.atTypes σ).OnConstructors δ (q.make σ A.terms δ) ((q.elim σ has r).value A.terms δ) := by
  intro A
  simp only [hits, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, E.sat]
  refine (forall_congr' fun i => Lem.ToHOL.equation_holds_iff _ _ _).trans ?_
  exact forall_comm.trans (forall_congr' fun δ => hit_iff q σ has f r (c.mod G X).terms δ)

theorem realizes_iff (E : EquationCompiler c) (X : B.Mod (c.sig G))
    (tests : ∀ row ∈ q.hits σ has f .bool E.emit, (B.I.obj (c.sig G)).Sat X row.2) :
    let A := (c.mod G X).reduct f
    letI := A.types
    (∀ δ, q.Realizes σ A.terms δ r) ↔
      (∀ row ∈ q.hits σ has f r E.emit, (B.I.obj (c.sig G)).Sat X row.2) ∧
      (q.exhaustive = true → ∀ δ, Function.Surjective (q.make σ A.terms δ)) ∧
      ∀ δ, (q.atTypes σ).OnMiss δ (q.make σ A.terms δ) ((q.elim σ has r).value A.terms δ) := by
  intro A
  let _ := A.types
  constructor
  · intro ok
    exact ⟨(hits_iff q σ has f r E X).mpr (fun δ => ((ok δ).2 p has).1),
      fun ex δ => (ok δ).1.2 ex, fun δ => ((ok δ).2 p has).2⟩
  · rintro ⟨rows, cover, miss⟩ δ
    have inj := (q.atTypes σ).injective_of_hits δ _ _ ((hits_iff q σ has f .bool E X).mp tests δ)
    refine ⟨⟨inj, fun ex => cover ex δ⟩, ?_⟩
    intro e he
    cases Option.some.inj (he.symm.trans has)
    exact ⟨(hits_iff q σ has f r E X).mp rows δ, miss δ⟩

end Silmaril.Logic.Lem.Directives.Family.Checked.Proofs
