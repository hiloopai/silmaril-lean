module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Defs
import Silmaril.Logic.Lem.Pattern.Linker.Expression.Guard.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Proofs
open Core Linker Elaboration Reconstruction.Expression

variable {w : World} {obs : @Observations w.types} {ps : List String}
    {ns : Namespace} {R : @Resolver w.types obs _ w.runtime ps.length}

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    letI := obs
    Realizes w.runtime δ (code (R := R)) (ready ns) (meaning δ) := by
  let _ := w.types
  let _ := obs
  intro q n qs tag xs ok
  cases tag with
  | @localLet ls Γ l bind rhs b a r s u =>
    obtain ⟨hit, fn, _, law⟩ := ok
    funext ρ
    let env := s.env δ ρ
    let bs : ∀ i, (u.arms.sites r i).Code w.frag := fun i => xs i.succ
    have win := (unary_hit R u.view u.pat u.linear (u.body xs) fn (u.payload xs) law hit δ env).2
    have first : First δ env ((fn.app (u.payload xs)).eval w.runtime δ env) (u.arms.clauses bs) 0
        ((u.selector xs).eval w.runtime δ env) := by
      exact win
    obtain ⟨i,σ,_,priority,eq⟩ := u.arms.first bs first
    erw [Term.eval, law, Row.payload, Source.Proofs.child_eval u.arg] at priority
    change (s.outward (u.selector xs)).eval w.runtime δ ρ = _
    rw [← s.eval_inward, s.in_out]
    exact eq.symm.trans (u.arms.select_eq priority (fun j => (bs j).eval w.runtime δ) _).symm

theorem licensed {P : Profile} {t : Surface.Target} {D : TypeModel} {host : Rules}
    (inc : (rulesWith P t D).Included host) (hr : w.rules = some host)
    (lib : Imports w.frame) (v : P.Evidence w.frame) :
    Licensed w ns (code (R := P.resolver v lib ns ps)) (ready ns) := by
  let _ := w.frame.types
  let _ : @Observations w.frame.types := P.observations v
  let R := P.resolver v lib ns ps
  intro q n qs tag xs ok children
  cases tag with
  | @localLet ls Γ l bind rhs b a r s u =>
    obtain ⟨hit,fn,hf,law⟩ := ok
    let init := fn.app (u.payload xs)
    let c : Clause w.frame.runtime l a r := ⟨.via u.view u.pat, u.linear, u.body xs⟩
    let src := Pattern.Expression.localBinding R bind
    let cs := [child (ps := ps) l src.2 init, child (ps := ps) (u.pat.scope l) rhs c.body]
    let bs : ∀ i, (u.arms.sites r i).Code w.frag := fun i => xs i.succ
    have ha : Aligned R [(src.1,rhs)] [c] := Source.Proofs.aligned u.arms bs
    have spec := denotes_guardedLet init (u.selector xs) c ha u.arities
      (unary_hit R u.view u.pat u.linear (u.body xs) fn (u.payload xs) law hit)
    let out := s.outward (u.selector xs)
    have rule : step P w.frame ns ps ls Γ (.letIn bind rhs) r out cs := by
      refine ⟨lib,v,l,s,?_⟩
      unfold out
      rw [s.in_out]
      exact spec
    have hx : Justified w ns (child (ps := ps) l src.2 init) := by
      unfold src
      rw [u.input]
      unfold Justified child init Row.payload
      erw [SameScope.outward_app, SameScope.out_in]
      exact .app hf (children 0)
    have hy : Justified w ns (child (ps := ps) (u.pat.scope l) rhs c.body) := by
      unfold Justified child c Row.body
      erw [SameScope.out_in]
      exact children 1
    have checked : ∀ p ∈ cs, Justified w ns p := List.forall_mem_cons.mpr ⟨hx, by simpa using hy⟩
    exact (Checked.adaptStep out cs hr (inc.2.2.2 _ _ _ _ _ _ _ _ _ rule) checked).lowers

end Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Proofs
