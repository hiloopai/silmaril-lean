module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Goals
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Whole.Meaning

/-! # Consistent interpretation of reconstructed directive operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole
open Core Elaboration Reconstruction Expression
variable {w v : World} {t : Surface.Target} {ns : Namespace} {ps : List String}

/-- The reference primitive assignment for a pure combinator is arbitrary.
The Boolean cases implement their truth conditions. -/
theorem Quote.eval {n m text} {Γ : Ctx n m} {a : Ty n} (q : Quote w t Γ text a)
    (M : @Model w.types w.frag) (δ : TyEnv n) :
    letI := w.types
    q.term.eval w.runtime δ = q.value M δ :=
  Proofs.quote q M δ

theorem Quote.realizes (M : @Model w.types w.frag) (δ : TyEnv ps.length) :
    letI := w.types
    Realizes (X := Quote.Form w t ps) w.runtime δ Quote.code Quote.ready (Quote.meaning M δ) := by
  rintro _ _ _ ⟨q⟩ _ _
  exact q.eval M δ

noncomputable def meaning (t : Surface.Target) (w : World) (ns : Namespace) (ps : List String)
    (δ : TyEnv ps.length) : Handler ((source t).forms w ns ps) (@Site.Value ps w.types δ) :=
  Handler.sum (X := Read.Inline.Form w t ns ps) (Y := Quote.Form w t ps)
    (Read.Inline.meaning w.runtime δ) (Quote.meaning w.runtime δ)

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ ((handlers t).code w ns ps) ((handlers t).ok w ns ps) (meaning t w ns ps δ) :=
  letI := w.types
  Realizes.sum (Read.Inline.realizesAt rfl δ) (Quote.realizes w.runtime δ)

section
variable {P : Whole.Profile} {A : Whole.Alignment P} {s : Scope} {d : Surface.Decl}
    {rows : Slots w d} {i : Fin (Whole.operands d.val).length} (f : Extension w v)

/-- Use a single final assignment. Only its reduct at the declaration
site has to interpret the constructors and the chosen source forms. -/
theorem eval_after (u : Reading A s rows i) (N : Interpretation v.frag)
    (δ : TyEnv (rows i).1.length) (μ : Handler (P.forms w s.visible (rows i).1) (@Site.Value _ N.types δ)) :
    letI := N.types
    let M := N.terms.reduct f.hom
    M.reduct w.data = Data.model → M.reduct w.lists = Lists.model →
    Realizes M δ (A.code w s.visible (rows i).1) (A.ok w s.visible (rows i).1) μ →
    ((rows i).2.term.map f.hom).eval N.terms δ = u.tree.denote M δ μ := by
  let _ := N.types
  intro M data lists valid
  exact (funext (Term.eval_map f.hom N.terms δ _)).trans (u.eval data lists valid)

/-- The designated assignment works simultaneously for every occurrence,
type instance and continuation, including later primitive batches. -/
theorem eval_runtime (on : w.rules.isSome) (u : Reading (handlers t) s rows i)
    (δ : TyEnv (rows i).1.length) :
    letI := w.types
    ((rows i).2.term.map f.hom).eval (v.runtimeAt f.types_eq) δ =
      u.tree.denote w.runtime δ (meaning t w s.visible (rows i).1 δ) := by
  let _ := w.types
  rw [funext (Term.eval_map f.hom (v.runtimeAt f.types_eq) δ _), f.runtime_reduct]
  exact u.eval (w.dataLaw on) (w.listsLaw on) (realizes δ)

end

/-- Apply precisely the source formals, preserving the residual value.
This theorem needs no primitive equations. -/
theorem applied_eval {m : Nat} (q : External.Prefix m) (b : Body w.frag q.scheme)
    {D : TypeModel} (M : Model w.frag) (δ : TyEnv q.params.length) (ρ : Env δ q.domains) :
    (applied q b).eval M δ ρ = Curried.uncurry δ q.domains q.result (b.value M δ) ρ :=
  Proofs.applied_eval q b M δ ρ

variable {s : Scope} {d : Surface.Decl} {k : Key}

theorem enabled (h : w.rules.map Rules.target = some t) : w.rules.isSome := by
  cases eq : w.rules <;> simp [eq] at *

/-- Recover the matching trees themselves and their meanings in a
single designated model after the actual job and any continuation. -/
theorem runtime {z : World} {f : Extension w v} (g : Extension v z) {pub}
    {x : Whole.Installation (contract t (source t)) f s d pub} (hx : law (handlers t) t x) :
    letI := w.types
    ∃ rows ht, ∃ h : Header t s f d pub rows, ∃ rs, x = certificate (handlers t) ht h rs ∧
      ∀ i (δ : TyEnv (rows i).1.length),
        ((rows i).2.term.map (f.comp g).hom).eval (z.runtimeAt (f.comp g).types_eq) δ =
          (rs i).tree.denote w.runtime δ (meaning t w s.visible (rows i).1 δ) := by
  obtain ⟨rows, ht, h, rs, eq⟩ := hx
  exact ⟨rows, ht, h, rs, eq, fun i δ => eval_runtime (f.comp g) (enabled ht) (rs i) δ⟩

/-- Supplies the semantic premise of `Whole.GoalTree.targets` for the
same source forms used by the concrete directive reader. -/
theorem goal_realized (x : Whole.GoalTree (alignment (handlers t) t) v) (on : v.rules.isSome) :
    x.Realized (Development.runtime x.claim.origin) (meaning t x.claim.origin x.saved.ns x.saved.params) :=
  let h := x.claim.extension.rules_eq ▸ on
  ⟨x.claim.origin.dataLaw h, x.claim.origin.listsLaw h, realizes⟩

theorem Recorded.no_install {f : Extension w v} {pub}
    (h : Recorded t s k f pub) : Development.installs f = false := by cases h <;> rfl

theorem Header.no_install {f : Extension w v} {pub rows}
    (h : Header t s f d pub rows) : Development.installs f = false := by
  cases h <;> first | rfl | exact Recorded.no_install (by assumption)

/-- Every admitted preceding interpretation, even with open imports,
has a unique extension. This gives no new backend or replacement equations. -/
theorem bijective {P : Whole.Profile} {f : Extension w v} {pub a}
    (h : contract t P f s d pub a) (Q : Development.InstallPolicy) (C : Development.Contract w.frag) :
    Function.Bijective (Development.inclusion Q f C).reduct :=
  Development.no_install_bijective Q f C (h.2.elim fun _ hdr => hdr.1.no_install)

/-- For an arbitrary assignment the written body means the actual
template on the declared prefix. Equating it to an existing symbol
in this model requires the corresponding scheme equation. -/
theorem template_value {P : Whole.Profile} {A : Whole.Alignment P} {ls e}
    (q : External.Prefix ls.length) (b : Body w.frag q.scheme)
    {i : Fin (Whole.operands d.val).length} (u : Reading A s (rhsSlots ls e q b) i)
    (N : Interpretation w.frag) (δ : TyEnv q.params.length)
    (μ : Handler (P.forms w s.visible q.params) (@Site.Value _ N.types δ)) :
    letI := N.types
    N.terms.reduct w.data = Data.model → N.terms.reduct w.lists = Lists.model →
    Realizes N.terms δ (A.code w s.visible q.params) (A.ok w s.visible q.params) μ →
    u.tree.denote N.terms δ μ = Curried.uncurry δ q.domains q.result (b.value N.terms δ) :=
  letI := N.types
  fun data lists laws => (u.eval data lists laws).symm.trans (funext (applied_eval q b N.terms δ))

/-- In the definitional expansion of any preceding assignment, applying
the new symbol to the written formals gives the original operand's meaning.
No replacement equation for this name is assumed. -/
theorem fresh_value {P : Whole.Profile} {A : Whole.Alignment P} {ls e sig}
    (b : Body w.frag sig) (q : External.Prefix ls.length) (same : sig = q.scheme)
    {i : Fin (Whole.operands d.val).length} (u : Reading A s (rhsSlots ls e q (same ▸ b)) i)
    (N : Interpretation w.frag) (δ : TyEnv q.params.length)
    (μ : Handler (P.forms w s.visible q.params) (@Site.Value _ N.types δ)) :
    letI := N.types
    N.terms.reduct w.data = Data.model → N.terms.reduct w.lists = Lists.model →
    Realizes N.terms δ (A.code w s.visible q.params) (A.ok w s.visible q.params) μ →
    u.tree.denote N.terms δ μ = Curried.uncurry δ q.domains q.result
      ((define b).extend N.terms q.scheme (same ▸ (.inr .fresh : (w.frag.sum (single sig)).Const sig)) δ) := by
  cases same
  exact template_value q b u N δ μ

private theorem saved (b : SavedBody w.runtime w.lookup k) {sig} (h : b.scheme = sig) (δ : TyEnv sig.arity) :
    letI := w.types
    (h ▸ b.term : Body w.frag sig).value w.runtime δ = w.runtime sig (h ▸ b.sym) δ := by
  cases h
  exact (b.agrees δ).symm

/-- The original uncurried RHS denotes the installed subject, including
any remaining function arguments, in the designated interpretation. -/
theorem replacement_value (on : w.rules.isSome) {ls e} (b : SavedBody w.runtime w.lookup k)
    (q : External.Prefix ls.length) (same : b.scheme = q.scheme)
    {i : Fin (Whole.operands d.val).length}
    (u : Reading (handlers t) s (rhsSlots ls e q (same ▸ b.term)) i)
    (δ : TyEnv q.params.length) (ρ : @Env _ _ w.types δ q.domains) :
    letI := w.types
    u.tree.denote w.runtime δ (meaning t w s.visible q.params δ) ρ =
      Curried.uncurry δ q.domains q.result (w.runtime _ (same ▸ b.sym) δ) ρ := by
  let _ := w.types
  exact (congrFun (template_value q _ u ⟨w.types, w.runtime⟩ δ _ (w.dataLaw on) (w.listsLaw on) (realizes δ)) ρ).trans
    (congrArg (fun a => Curried.uncurry δ q.domains q.result a ρ) (saved b same δ))

variable {a : External.Special t s d.val} (p : External.Inputs w.frame a)
    (rs : ∀ i, Reading (handlers t) s (holes p) i) (δ : TyEnv p.params.length)

/-- Feed the native operation the meanings of the original expressions,
in written order, retaining the multiplicity of repeated holes. -/
noncomputable def holeValues (ρ : @Env _ _ w.types δ p.domains) : @Env _ _ w.types δ p.types :=
  letI := w.types
  fun i => (rs (i.cast (count p).symm)).tree.denote w.runtime δ (meaning t w s.visible p.params δ) ρ

theorem holeValues_eq (on : w.rules.isSome) (ρ : @Env _ _ w.types δ p.domains) :
    letI := w.types
    holeValues p rs δ ρ = fun i => (p.args i).eval w.runtime δ ρ :=
  letI := w.types
  funext fun i => congrFun
    ((rs (i.cast (count p).symm)).eval (w.dataLaw on) (w.listsLaw on) (realizes δ)).symm ρ

/-- Even an absent or disagreeing operation has the same use semantics
on the issued terms and the reconstructed operands. To identify this
with the source function, use the separate external printer laws. -/
theorem special_use (on : w.rules.isSome) (f : External.Formats w.types) {m} {Γ : Ctx p.params.length m}
    (args : Inline.Sub w.frag p.domains Γ) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    p.use f args δ ρ =
      (p.lookup f δ).map fun op => op (holeValues p rs δ (fun i => (args i).eval w.runtime δ ρ)) := by
  let _ := w.types
  rw [holeValues_eq p rs δ on]
  exact congrArg (fun xs => (p.lookup f δ).map (· xs)) (funext fun i => Inline.eval_subst w.runtime δ (p.args i) args ρ)

end Silmaril.Logic.Lem.Directives.Linker.Whole
