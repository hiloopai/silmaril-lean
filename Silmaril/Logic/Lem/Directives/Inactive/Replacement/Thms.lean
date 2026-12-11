module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Check
public import Silmaril.Logic.Lem.Directives.Inactive.Thms

/-! # Using an independently checked Lem replacement -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement
open Core Elaboration CrossTarget Indreln.Binders
variable {ss t path l dst kind id xs rhs} {d : Spine t ss} (a : Body d path l dst kind id xs rhs)

/-- A checked term has the source type before dictionary translation. -/
def Body.plain : Elaboration.Body (a.site.view a.key a.fuel).frag a.req.2.plain := a.body.term

/-- Adapt the replacement to callers of the lowered symbol. Its class
parameters are accepted, but were out of scope when checking its RHS. -/
def Body.closed : Elaboration.Body (a.site.view a.key a.fuel).frag a.req.2.lower :=
  Classes.abstractArgs (a.req.2.domains Ty.param) (rename (fun i => i.elim0) a.plain)

variable {T : TypeModel} (M : Model (a.site.view a.key a.fuel).frag)

theorem Body.eval_closed (δ : TyEnv a.req.2.plain.arity) (ds : Env δ (a.req.2.domains Ty.param)) :
    Curried.uncurry δ _ _ (a.closed.value M δ) ds = a.plain.value M δ := by
  erw [Body.closed, Term.value, Classes.eval_abstractArgs, eval_rename]
  exact congrArg (a.plain.eval M δ) (funext fun i => i.elim0)

/-- Even under open caller binders, the unused dictionary arguments
can be supplied as arbitrary typed terms. -/
theorem Body.eval_dictionaries {m} {Γ : Ctx a.req.2.plain.arity m}
    (δ : TyEnv a.req.2.plain.arity) (ρ : Env δ Γ)
    (ds : ∀ i, Term (a.site.view a.key a.fuel).frag Γ (a.req.2.domains Ty.param i)) :
    (Linker.beta (Term.apps (rename (fun i => i.elim0) a.closed) ds)).eval M δ ρ = a.plain.value M δ := by
  erw [Linker.eval_beta, Term.eval_apps, eval_rename]
  erw [show (Ren.pull (fun i => i.elim0) ρ : Env δ Fin.elim0) = (fun i => i.elim0) from funext fun i => i.elim0]
  exact a.eval_closed M δ _

/-- A private candidate may agree with the original definition for
every interpretation of its additional symbols. This is stronger than
the agreement needed at one applied use. -/
def Agrees (w : World) {G : Fragment} (k : Key) (s : Scheme) (u : Elaboration.Body (w.frag.sum G) s)
    (c : w.frag.Const s) : Prop :=
  letI := w.types
  w.lookup k = some ⟨s, c⟩ ∧ ∀ N : @Model w.types G,
    @Term.value _ w.types _ _ (w.runtime.sum N) u = w.runtime s c

/-- Substitute at any type instance of the canonical subject in any
caller context. Private imports need no fixed interpretation here. -/
theorem Agrees.substitute {w : World} {G : Fragment} {k s u c}
    (h : Agrees w (G := G) k s u c) (N : @Model w.types G)
    {n m} {Γ : Ctx n m} (σ : Fin s.arity → Ty n) (δ : TyEnv n) (ρ : @Env n m w.types δ Γ) :
    letI := w.types
    let r : Ref (w.frag.sum G) n := ⟨s, .inl c, σ⟩
    (Linker.insertBody r u).eval (w.runtime.sum N) δ ρ = r.eval (w.runtime.sum N) δ :=
  letI := w.types
  Linker.eval_insertBody (w.runtime.sum N) ⟨s, .inl c, σ⟩ u (h.2 N) δ ρ

/-- Compare with the earlier saved body up to beta and eta. A missing
body or an unknown symbol identity can make the comparison inconclusive. -/
def agreement? (w : World) {G : Fragment} (k : Key) (s : Scheme) (u : Elaboration.Body (w.frag.sum G) s) :
    Option {c // Agrees w k s u c} :=
  letI := w.types
  letI := Library.Adapter.sameScheme
  match w.bodyAt k with
  | none => none
  | some ⟨q, c, found, b, hb⟩ =>
    if e : q = s then do
      let old : Elaboration.Body w.frag s := e ▸ b
      let sym : w.frag.Const s := e ▸ c
      have h : w.lookup k = some ⟨s, sym⟩ ∧ old.value w.runtime = w.runtime s sym := by
        cases e; exact ⟨found, (funext hb).symm⟩
      let ⟨eq⟩ ← Linker.compareFunctionsWith (w.symbolEq.sum .unknown) (s := s) u (old.map Hom.left)
      return ⟨sym, h.1, fun N => (eq _ (w.runtime.sum N)).trans
        ((funext fun δ => Term.eval_left w.runtime N δ old _).trans h.2)⟩
    else none

def Body.agreement? :=
  Replacement.agreement? a.site.world (G := Classes.Adapter.privateNames) a.key a.req.2.lower a.closed

/-- Recover the typed body or the actual outstanding occurrence,
without a promise that a quoted printer has been interpreted. -/
theorem Covered.excluded {ss t path l dst kind id xs rhs} {d : Spine t ss}
    (ok : Covered d (path, ⟨l, .directive (.termRep dst kind id xs (.replacement rhs))⟩))
    (src : (path, ⟨l, .directive (.termRep dst kind id xs (.replacement rhs))⟩) ∈ declarations d.source.inputs)
    (off : [t].contains dst = false) :
    (path, ⟨l, .directive (.termRep dst kind id xs (.replacement rhs))⟩) ∈ outstanding d.source.inputs [t] ∨
      Nonempty (Witness d path l dst kind id xs rhs) := by
  simp only [Covered, input?, Coverage, off, Bool.false_eq_true, false_or] at ok
  exact ok.imp_left fun q => outstanding_iff.mpr ⟨src, off, q⟩

theorem Pair.factories {h : Spine .hol ss} {i : Spine .isabelle ss} (p : Pair h i path l dst kind id xs rhs) :
    Nonempty (Factories.Table p.val.1.site.world p.val.2.site.world p.val.1.site.info.context.factories) :=
  p.val.1.body.factories p.val.2.body p.property.2.2.2

end Silmaril.Logic.Lem.Directives.Inactive.Replacement
