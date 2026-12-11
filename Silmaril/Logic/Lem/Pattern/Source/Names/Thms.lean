module

public import Silmaril.Logic.Lem.Pattern.Source.Names.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Names

/-! # Spelling guarantees at original typed pattern occurrences -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression Elaboration
open NameRestriction (Safe Allowed Table rowNames)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Pattern.Expression.Rows} {ns : Namespace} {rs : Table}

/-- The typed scope check covers every original row, including unreachable ones. -/
theorem Arms.named_iff (A : Arms R l a rows) :
    A.Named rs ↔ ∀ i, ∀ o ∈ (A.pat i).occurrences, Allowed rs o.type o.name :=
  Proofs.named_iff A

/-- On the first hit each new value is uniquely determined at its
typed occurrence, its name is allowed and the outer environment survives. -/
theorem Arms.named_bindings (A : Arms R l a rows) (ok : A.Named rs)
    {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a} {i σ} (hit : A.Priority δ ρ x i σ) :
    ∃ es, ((A.pat i).scope l).entries δ σ = es ++ l.entries δ ρ ∧
      List.Forall₂ (BindingAt.Exact M δ x) (A.pat i).occurrences es ∧
      (∀ b ∈ es, Allowed rs b.2.1 b.1) ∧
      (A.pat i).occurrences.map BindingAt.name = Pattern.Expression.namesWith (R.bindsName l) (rows.get i).1 :=
  Proofs.named_bindings A ok hit

/-- Relate the file pass to direct source typing. The additional test
only compares lexical choices. No RHS typing, reachability or equality
of independently inferred types is assumed. -/
theorem Form.named_of_safe (L : Includes M Lists.model) {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code F) (h : tag.agrees ns)
    (safe : Safe rs ns q.locals q.ctx q.node (code L tag bs).erase) : tag.Named rs :=
  Proofs.named_of_safe L tag bs h safe

/-- Adding spelling checks preserves the licensing and interpretation
proofs used with other source profiles. -/
theorem named_licensed {w : World} {obs : @Observations w.types}
    {view : @Resolver w.types obs _ w.runtime ps.length}
    {c : Handler (Form view) (Site.Code w.frag)} (h : Licensed w ns c strict) :
    Licensed w ns c (named rs) := fun tag bs ok => h tag bs ok.1

theorem named_realizes {I : TypeModel} {N : @Model I F} {δ : TyEnv ps.length}
    {c : Handler (Form R) (Site.Code F)} {v : Handler (Form R) (@Site.Value ps I δ)}
    (h : Realizes N δ c strict v) : Realizes N δ c (named rs) v :=
  fun tag bs ok => h tag bs ok.1

end Silmaril.Logic.Lem.Pattern.Source
