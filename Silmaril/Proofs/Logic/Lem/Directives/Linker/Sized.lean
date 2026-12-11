module

public import Silmaril.Logic.Lem.Directives.Linker.Sized.Semantics

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Sized.Proofs
open Numeric Numeric.Source
open Meaning.Varying (Incoming atModel payloads read_plain)
variable {T : Core.TypeModel} {s : Signature} {w v : Elaboration.Frame}
  {xs : List Surface.Name} {ls inner : Locals s} {a r : s.params.Ty}
  (h : Formals s xs ls a inner r) (u : Code w.frag s inner r)
  (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)

private theorem inputs (M : Incoming w) : payloads w M ν ok (h.close u) → payloads w M ν ok u := by
  induction h with
  | done => exact id
  | bind _ ih => exact ih u

private theorem close (M : @Core.Model (Vector.types T) w.frag) (δ : Core.TyEnv s.params.types.length) :
    h.abstract ν δ (u.eval M ν ok δ) = (h.close u).eval M ν ok δ := by
  induction h with
  | done => rfl
  | bind _ ih =>
    let _ := Vector.types T
    funext ρ x
    exact congrFun (ih u) (ρ.push x)

variable {t dst : Surface.Target} {scope : Elaboration.Scope}
  {path : Surface.Path} {e : Surface.Expr} {x : String}

theorem agrees (a : Definition t dst T w v scope path xs e x) (M : Incoming w)
    (nums : ∀ ν ok, payloads w M ν ok a.body.term) :
    a.value a.trees M = a.sig.scheme.denote (atModel a.before M) a.body.term := by
  let _ := Vector.types T
  funext ν ok δ
  let use := inputs a.body.formals a.body.checked.term ν ok M (nums ν ok)
  have rhs := (read_plain a.before ok a.body.checked.lowers).choose_spec M trivial use δ
  have whole := (congrArg (fun f => a.body.formals.abstract ν δ f) (funext rhs)).trans
    (close a.body.formals a.body.checked.term ν ok (atModel a.before M) δ)
  exact congrArg (cast (congrArg HOL.Pointed.carrier (a.sig.scheme.body.denote_erase ν δ)))
    (congrFun whole (fun j => j.elim0))

open Elaboration (Job World CheckedInstallation Extension)
theorem linked {ss l} (b : Standard.Linked t ss)
    (job : Job.install scope ⟨l, .directive (.termRep dst .function path xs (.replacement e))⟩
      {families := [x]} ∈ b.development.files.jobs) :
    ∃ (w : World) (i : CheckedInstallation w scope ⟨l, .directive (.termRep dst .function path xs (.replacement e))⟩
        {families := [x]}) (_ : Extension i.world b.development.world),
      Nonempty (Definition t dst b.prepared.types w.frame i.world.frame scope path xs e x) := by
  obtain ⟨prior, i, tail, _⟩ := b.development.installed job
  refine ⟨prior, i, tail, ?_⟩
  obtain ⟨reg, hr, law⟩ := i.justified
  have policy := (i.extension.comp tail).rules_eq.symm.trans b.development.files.extension.rules_eq
  cases Option.some.inj (hr.symm.trans policy)
  have h := b.prepared.familyRepresentation (law.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩) rfl (List.cons_ne_nil _ _)
  generalize i.world.frame = frame at h ⊢
  cases h with
  | spec bad => cases bad
  | representation a => exact ⟨a⟩

end Silmaril.Logic.Lem.Directives.Linker.Sized.Proofs
