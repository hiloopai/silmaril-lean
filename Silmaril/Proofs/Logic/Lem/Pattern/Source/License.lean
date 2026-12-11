module

public import Silmaril.Logic.Lem.Pattern.Source.Rows
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Meaning
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Proofs
open Core Linker Reconstruction.Expression Elaboration

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} (L : Includes M Lists.model)

theorem input_premises {src : Surface.Expr} {rows : Pattern.Expression.Rows} (A : Arms R l a rows)
    (bs : ∀ i, Site.Code F (Fin.cons (α := fun _ => Site ps) (atScope l src a) (A.sites r) i)) :
    premises (Fin.cons (atScope l src a) (A.sites r)) bs =
      child l src ((scope l).property.inward (bs 0)) :: bodies rows (A.clauses fun i => bs i.succ) := by
  erw [bodies_eq A (r := r) (fun i => bs i.succ)]
  unfold premises
  rw [List.ofFn_succ]
  unfold child
  erw [SameScope.out_in]
  rfl

theorem denotes {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code F) (ok : strict tag bs) :
    ∃ (l : Locals ps.length) (s : SameScope l q.locals q.ctx),
      Denotes R l q.node (s.inward (code L tag bs)) (premises qs bs) := by
  cases tag with
  | @input ls Γ e src rows l a r s h A =>
    let u := (scope l).property.inward (bs 0)
    let ys : ∀ i, (A.sites r i).Code F := fun i => bs i.succ
    let cs := A.clauses ys
    have cover : InputCoverage e u cs := by
      cases h
      · exact (A.exhaustive_iff ys).mp ok
      · intro δ ρ
        apply (hits A ys).mp
        rw [show u.eval M δ ρ = _ from child_eval _ (bs 0) δ ρ]
        exact ok δ ρ
    have all : ∀ δ ρ, ∃ c ∈ cs, ∃ σ, c.pat.Matches δ (u.eval M δ ρ) l ρ σ := by
      cases h
      · exact fun δ ρ => (first_exists_iff δ ρ _ cs).mp (cover δ ρ _)
      · exact cover
    refine ⟨l,s,?_⟩
    change Denotes R l e (s.inward (s.outward (Partial.atInput R L u cs))) _
    rw [s.in_out, input_premises A]
    refine .input u cs _ h (aligned A ys) cover ?_ A.arities
    intro δ ρ
    exact (((Partial.atInput_iff R L u cs δ ρ _).mp rfl).onDomain (all δ ρ)).mp rfl
  | @function ls Γ e k rows l r s ts h A =>
    let cs := A.clauses bs
    have cover := (A.exhaustive_iff bs).mp ok
    refine ⟨l,s,?_⟩
    change Denotes R l e (s.inward (s.outward (functionCode R L ts cs))) _
    rw [s.in_out, ← bodies_eq A bs]
    refine .function ts cs _ h (aligned A bs) cover ?_ A.arities
    intro δ ρ xs
    exact ((function_returns L ts cs δ ρ xs).onDomain ((hits A bs).mp (ok δ ρ _))).mp rfl

variable {P : Profile} {t : Surface.Target} {q : Rules} {w : World} {ns : Namespace}

theorem licensed (inc : (rulesWith P t D).Included q) (hr : w.rules = some q)
    (lib : Imports w.frame) (v : P.Evidence w.frame)
    (lists : @Includes w.types _ _ w.runtime (@Lists.model w.types)) :
    Licensed w ns (code (R := P.resolver v lib ns ps) lists) strict := by
  intro site n qs tag bs ok children
  let t := code lists tag bs
  have rule : step P w.frame ns ps site.locals site.ctx site.node site.type t (premises qs bs) :=
    ⟨lib,v,denotes lists tag bs ok⟩
  have checked : ∀ c ∈ premises qs bs, Justified w ns c := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact children i
  exact (Checked.adaptStep t (premises qs bs) hr (inc.2.2.2 _ _ _ _ _ _ _ _ _ rule) checked).lowers

end Silmaril.Logic.Lem.Pattern.Source.Proofs
