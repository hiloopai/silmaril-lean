module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Forms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Thms

/-! # Sufficient primitive agreements for an existing sugar tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression

variable {ps : List String} {T : TypeModel} [O : @Observations T]
    {F : Fragment} {M : Model F} (R : Config M ps.length)

/-- Occurrences in the fixed operations only. Each reference retains its
complete substitution, including phantom type arguments. -/
def refs {q : Site ps} {n} {qs : Fin n → Site ps} (tag : forms R q qs) : List (Ref F ps.length) :=
  (Form.ops tag).flatMap fun op => Lem.ToHOL.refs op.2.2.2

def onRefs (P : Ref F ps.length → Prop) : Condition (forms R) F :=
  fun tag _ => ∀ r ∈ refs R tag, P r

variable (N : Model F) (δ : TyEnv ps.length)

/-- A sufficient condition for an already recovered tag, even when
it occurs inside a tree with other profiles. -/
theorem agrees_of_refs {q : Site ps} {n} {qs : Fin n → Site ps} (tag : forms R q qs)
    (same : ∀ r ∈ refs R tag, r.eval N δ = r.eval M δ) : Agree N M δ (Form.ops tag) :=
  fun op use => funext fun ρ =>
    Lem.Standard.VerifiedTargets.Emitted.Quantified.eval_eq N M δ op.2.2.2
      (fun r hr => same r (List.mem_flatMap.mpr ⟨op, use, hr⟩)) ρ

/-- The predicate can select instances in a shared primitive table. When
used with Tree.Meets, only forms present in the given tree need coverage. -/
theorem realizes_of_refs (library : LibraryAt R.library N) (P : Ref F ps.length → Prop)
    (same : ∀ r, P r → r.eval N δ = r.eval M δ) :
    Realizes N δ (code R) (onRefs R P) (valueIn R N δ) :=
  fun tag cs h => realizesIn R N δ library tag cs (agrees_of_refs R N δ tag fun r hr => same r (h r hr))

variable {w : Elaboration.World} {K : Model w.frag} {cfg : Config K ps.length}
  (P : Ref w.frag ps.length → Prop)

/-- Filter an existing proposal by symbolic instances before checking the
children. No operation in either model needs to run. -/
def restrict [DecidablePred P] (f : Read.Proposer w (code cfg) (ready cfg)) :
    Read.Proposer w (code cfg) (onRefs cfg P) := fun q t => do
  let u ← f q t
  if h : ∀ r ∈ refs cfg u.tag, P r then
    return ⟨u.count, u.sites, u.tag, u.children, u.emits, h⟩
  else none

theorem licensed_onRefs {ns} (h : Licensed w ns (code cfg) (ready cfg)) :
    Licensed w ns (code cfg) (onRefs cfg P) :=
  fun tag cs _ => h tag cs trivial

open Lem.Standard.VerifiedTargets

variable {u : Elaboration.World} (e : Elaboration.Extension u w) {m : Nat}

/-- Reduce an operation instance through the actual definition history.
Primitive batches survive in the table. -/
def inputsOf (r : Ref w.frag m) : List (Ref (Imports e) m) :=
  Lem.ToHOL.refs (residual e (.global (Γ := Fin.elim0) r))

omit O in
theorem same_of_inputs {A B : Model w.frag} {pol pol' : Development.InstallPolicy}
    {C C' : Development.Contract u.frag}
    (a : Interpretation.mk T A ∈ (Development.follow pol e C).admitted)
    (b : Interpretation.mk T B ∈ (Development.follow pol' e C').admitted)
    (δ : TyEnv m) (r : Ref w.frag m)
    (same : ∀ i ∈ inputsOf e r, i.eval (A.reduct (includeImports e)) δ = i.eval (B.reduct (includeImports e)) δ) :
    r.eval A δ = r.eval B δ :=
  let t := Term.global (Γ := Fin.elim0) r
  (residual_eval e a t δ (fun i => i.elim0)).symm.trans
    ((Emitted.Quantified.eval_eq _ _ δ _ same _).trans (residual_eval e b t δ (fun i => i.elim0)))

end Silmaril.Logic.Lem.Sugar.Source.Meaning
