module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Defs

/-! # Soundness of reading an inline expansion as a use of the source symbol -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Proofs
open Core Elaboration Directives
variable {w : World} {target : Surface.Target} {ns : Namespace} {ps : List String} {r : Rules}

theorem licensed (inc : (Linker.rules target).Included r) (hr : w.rules = some r) :
    Licensed w ns (X := Form w target ns ps) code ready := by
  intro q n qs tag ts _ cs
  cases tag with
  | @ref ls Γ p k b args free found mark _ =>
    let u : Ref w.frag ps.length := ⟨b.scheme, b.sym, args⟩
    let t := Linker.insertBody (Γ := Γ) u b.term
    have h : Lowers w ns ps ls Γ (.ident p) u.type (t.map (Hom.id _)).erase :=
      (Linker.unfoldRef (Γ := Γ) inc hr free found mark u b.found b.term (funext b.agrees).symm).lowers
    rw [Term.map_id] at h
    exact h
  | app mark =>
    exact (Linker.contract inc hr mark ⟨ts 0, cs 0⟩ ⟨ts 1, cs 1⟩).lowers

theorem realizes (M : Interpretation w.frag)
    (eqs : ∀ e ∈ equations w target ns, ToHOL.family.holds M e) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := Form w target ns ps) M.terms δ code ready (meaning M.terms δ) := by
  let _ := M.types
  intro q n qs tag ts _
  cases tag with
  | ref b args _ found mark selected =>
    have eq := (Development.body_equation_iff M b.sym b.term).mp
      (eqs _ ⟨_, _, found, mark, b, selected, rfl⟩)
    exact funext (Linker.eval_insertBody M.terms ⟨b.scheme, b.sym, args⟩ b.term (funext eq).symm δ)
  | app _ =>
    exact funext (Directives.Inline.eval_apply M.terms δ (ts 0) (ts 1))

private theorem equation_of_generic {k} (b : SavedBody w.runtime w.lookup k)
    (M : Interpretation w.frag) {n : Nat} (arity : n = b.scheme.arity)
    (h : letI := M.types
      ∀ (args : Fin b.scheme.arity → Ty n) (δ : TyEnv n),
        let u : Ref w.frag n := ⟨b.scheme, b.sym, args⟩
        (Linker.insertBody (Γ := Fin.elim0) u b.term).value M.terms δ = u.eval M.terms δ) :
    ToHOL.family.holds M (ToHOL.equation (Indreln.Binders.global b.sym) b.term) := by
  subst n
  let _ := M.types
  apply (Development.body_equation_iff M b.sym b.term).mpr
  intro δ
  have hx := h Ty.param δ
  apply eq_of_heq
  refine ((cast_heq _ _).symm.trans (heq_of_eq hx.symm)).trans ?_
  refine (heq_of_eq (Indreln.Binders.eval_rename M.terms δ
    (Directives.Inline.instantiate Ty.param (Δ := Fin.elim0) (fun i => i.elim0) b.term)
    (fun i => i.elim0) (fun i => i.elim0))).trans ?_
  exact Directives.Inline.eval_instantiate M.terms δ Ty.param b.term _ _ (fun i => i.elim0) (fun i => i.elim0)

theorem equations_of_realizes (M : Interpretation w.frag)
    (h : letI := M.types
      ∀ (ps : List String) (δ : TyEnv ps.length),
        Realizes (X := Form w target ns ps) M.terms δ code ready (meaning M.terms δ)) :
    ∀ e ∈ equations w target ns, ToHOL.family.holds M e := by
  let _ := M.types
  rintro _ ⟨p, k, found, mark, b, selected, rfl⟩
  let ps := List.replicate b.scheme.arity ""
  apply equation_of_generic b M (n := ps.length) List.length_replicate
  intro args δ
  let tag := Form.ref (ls := []) (Γ := Fin.elim0) (ps := ps) b args rfl found mark selected
  exact congrFun (h ps δ tag (fun i => i.elim0) trivial) (fun i => i.elim0)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Proofs
