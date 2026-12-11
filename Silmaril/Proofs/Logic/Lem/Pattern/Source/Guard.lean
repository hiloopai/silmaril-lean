module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Defs
public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.License
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Proofs
open Core Linker Reconstruction.Expression Elaboration

variable {w : World} {obs : @Observations w.types} {ps : List String}
  (R : @Resolver w.types obs _ w.runtime ps.length)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types))

theorem eval_eq {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code w.frag) (δ : TyEnv ps.length) :
    letI := w.types
    (code R L tag bs).eval w.runtime δ = (Source.code L tag bs).eval w.runtime δ := by
  let _ := w.types
  let _ := obs
  unfold code
  split
  · cases tag with
    | @input ls Γ e src rows l a r s h A =>
      let u := (scope l).property.inward (bs 0)
      let cs := A.clauses fun i => bs i.succ
      simp only [localCode]
      split
      · rename_i out _
        funext ρ
        change (s.outward out.val).eval w.runtime δ ρ = (s.outward (Partial.atInput R L u cs)).eval w.runtime δ ρ
        rw [← s.eval_inward, s.in_out, ← s.eval_inward, s.in_out]
        exact ((Partial.atInput_iff R L u cs δ (s.env δ ρ) _).mp rfl).hit (out.property δ (s.env δ ρ)) |>.symm
      · rfl
    | function => rfl
  · rfl

private theorem change_code {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
    {v : Resolver M ps.length} {l : Locals ps.length} {e : Surface.ExprNode} {r : Ty ps.length}
    {cs : List (Premise F ps)} {t u : Term F l.ctx r}
    (h : Denotes v l e t cs) (eq : ∀ δ, u.eval M δ = t.eval M δ) : Denotes v l e u cs := by
  cases h with
  | input x rows _ src a full win ar =>
    exact .input x rows _ src a full (fun δ ρ => by rw [eq]; exact win δ ρ) ar
  | function ts rows _ src a full win ar =>
    exact .function ts rows _ src a full (fun δ ρ xs => by rw [eq]; exact win δ ρ xs) ar

theorem licensed {ns : Namespace} {P : Profile} {t : Surface.Target} {D : TypeModel} {r : Rules}
    (inc : (rulesWith P t D).Included r) (hr : w.rules = some r)
    (lib : Imports w.frame) (v : P.Evidence w.frame) :
    Licensed w ns (code (P.resolver v lib ns ps) L) strict := by
  let _ := w.types
  let _ := P.observations v
  let view := P.resolver v lib ns ps
  intro q n qs tag bs ready children
  obtain ⟨l,s,ok⟩ := Source.Proofs.denotes L tag bs ready
  let out := code view L tag bs
  have rule : step P w.frame ns ps q.locals q.ctx q.node q.type out (premises qs bs) := by
    refine ⟨lib,v,l,s,change_code ok ?_⟩
    intro δ
    funext ρ
    have eq := congrFun (eval_eq view L tag bs δ) (toScope s δ ρ)
    erw [← s.eval_inward, ← s.eval_inward, Source.Proofs.env_to] at eq
    exact eq
  have checked : ∀ c ∈ premises qs bs, Justified w ns c := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact children i
  exact (Checked.adaptStep out (premises qs bs) hr (inc.2.2.2 _ _ _ _ _ _ _ _ _ rule) checked).lowers

end Silmaril.Logic.Lem.Pattern.Source.Guard.Proofs
