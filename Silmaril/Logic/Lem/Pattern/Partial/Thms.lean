module

public import Silmaril.Logic.Lem.Pattern.Partial.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Match

/-! # First-row and no-match laws for the point interpretation -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial
open Core

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n : Nat} {l : Locals n} {a r : Ty n} {δ : TyEnv n} {ρ : Env δ l.ctx} {x : Val δ a}
  {cs : List (Clause M l a r)} {d y z : Val δ r}

theorem Returns.hit (h : Returns δ ρ x cs d y) {i} (k : First δ ρ x cs i z) : y = z := by
  rcases h with ⟨j, w⟩ | ⟨no, _⟩
  · exact (First.unique δ w k).2
  · exact (no ((first_exists_iff δ ρ x cs).mp ⟨i, z, k⟩)).elim

theorem Returns.miss (h : Returns δ ρ x cs d y) (no : ¬ ∃ c ∈ cs, ∃ σ, c.pat.Matches δ x l ρ σ) :
    y = d :=
  (h.resolve_left fun ⟨i, k⟩ => no ((first_exists_iff δ ρ x cs).mp ⟨i, y, k⟩)).2

theorem Returns.unique (h : Returns δ ρ x cs d y) (k : Returns δ ρ x cs d z) : y = z :=
  k.elim (fun ⟨_, w⟩ => h.hit w) (fun ⟨no, e⟩ => (h.miss no).trans e.symm)

/-- On the domain this interpretation agrees with any other completion,
including one whose off-domain behavior depends on the environment. -/
theorem Returns.onDomain (h : Returns δ ρ x cs d y) (ok : ∃ c ∈ cs, ∃ σ, c.pat.Matches δ x l ρ σ) :
    y = z ↔ ∃ i, First δ ρ x cs i z :=
  ⟨fun e => e ▸ h.resolve_right (fun k => k.1 ok), fun ⟨_, w⟩ => h.hit w⟩

theorem atInput_iff (R : Resolver M n) (L : Includes M Lists.model)
    (u : Term F l.ctx a) (cs : List (Clause M l a r)) (δ : TyEnv n) (ρ : Env δ l.ctx) (y : Val δ r) :
    (atInput R L u cs).eval M δ ρ = y ↔ Returns δ ρ (u.eval M δ ρ) cs (r.denote δ).point y :=
  let h := Proofs.atInput_returns R L u cs δ ρ
  ⟨fun e => e ▸ h, h.unique⟩

open Elaboration Linker
variable {P : Profile} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {src : Surface.Expr} {rows : Expression.Rows} {b : Ty ps.length}

/-- Inversion works also for terms built by the original total rules.
`SameScope.eval_mapped` carries the result to the final runtime. -/
theorem origin {q : Rules} {v : World} {t : Term v.frag Γ b}
    (only : GovernedExpr P q (.cases (some src) rows)) (hr : v.rules = some (Partial.rules P q))
    (h : Lowers v ns ps ls Γ (.cases (some src) rows) b t.erase) :
    ∃ (w : World) (f : Extension w v) (u : Term w.frag Γ b) (cs : List (Premise w.frag ps)),
      t = u.map f.hom ∧ Step P w.frame ns ps ls Γ (.cases (some src) rows) b u cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase :=
  Proofs.origin only hr h

end Silmaril.Logic.Lem.Pattern.Partial
