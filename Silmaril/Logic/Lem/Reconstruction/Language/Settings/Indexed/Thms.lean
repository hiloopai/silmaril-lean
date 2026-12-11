module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Emit
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Quotation
public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Thms

/-! # Refining an indexed directive at all admitted specializations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
open Core Elaboration Directives.Linker
variable {t : Surface.Target} {g out : Store} {s : Scope} {id : Surface.Path} {D : TypeModel}

/-- Implement a fresh family by abstracting its hidden arguments outside
the public replacement. For a live subject this equation needs proof. -/
theorem family_of_curry {k q} {M : @Model D (Qualified.fragment g)} {v : Values D q.plain}
    (seen : (Numeric.Class.signatures g.numeric).lookup k = some q)
    (eq : ∀ (ν : Width q.plain) δ, Qualified.lower_eq q ν.val ▸ M _ (.family k q seen ν.val ν.property) δ =
      Curried.curry δ (Qualified.domains q ν.val) _ (fun _ => v ν δ)) :
    FamilyAgrees k q M v := by
  refine ⟨seen, fun ν δ ds => ?_⟩
  dsimp only
  erw [eq ν δ, Curried.uncurry_curry]

theorem family_stable {k q} {A B : Valuation D g} (old : A.Retains B) (v : Values D q.plain) :
    FamilyAgrees k q A.qualified v ↔ FamilyAgrees k q B.qualified v := by
  unfold FamilyAgrees
  exact exists_congr fun h => forall_congr' fun ν => by
    rw [old.qualified (.family (k := k) (q := q) (x := h) (y := h) (ν := ν.val) (ok := ν.property))]

private theorem cancel {n} (δ : TyEnv n) {a b : Ty n} (eq : a = b) (x : @Val _ D δ a) :
    (eq.symm ▸ (eq ▸ x : Val δ b) : Val δ a) = x := by cases eq; rfl

/-- A template satisfying the projection equation returns the declared
component of a constructed record, even if another slot has its type. -/
theorem Projection.on_build {f : Selector t s id} {P} (p : Projection f P D) (h : p.Typed)
    {v : Values D f.sig} (eq : p.value h = v) (ν : Width f.sig) (δ : TyEnv f.sig.params.types.length)
    (xs : Curried.Args δ (p.branch ν).arg) :
    ((h ν).symm ▸ v ν δ : Val δ (.arr (p.branch ν).self ((p.branch ν).arg p.field.slot)))
      ((p.branch ν).build δ xs) = xs p.field.slot := by
  subst v
  unfold Projection.value
  erw [cancel δ (h ν), Datatype.Adapter.Focus.project_build]

variable {kind : Surface.Component} {xs : List Surface.Name} {e : Surface.Expr} {sig : Numeric.Source.Signature}
    {pub : Publication} {l : Surface.Span} {w v : World} {f : Symbols g w}
    (a : Template s.visible kind xs e sig) (u : Subject t g s id xs e kind sig pub out)
    {ts : (a.plan l t id).Terms g s} (es : Plan.Emissions ts f)

/-- The emitted closed Core term still lowers the original template,
including its written formals, in the preceding namespace. -/
def implementation (ν : Width sig) (ok : (es (first rfl) ν).Permitted) :
    Checked w s.visible sig.params.types [] Fin.elim0 (Field.template xs e).val (sig.scheme.body.erase ν.val) :=
  ⟨(a.opening ν).term (es (first rfl) ν).code, (a.opening ν).lowers rfl (es (first rfl) ν).tree ok⟩

def emitted (M : @Model D w.frag) : Values D sig :=
  fun ν => ((a.opening ν).term (es (first rfl) ν).code).value M

theorem implements_iff (I : Basis D) (M : Model w.frag) (B : Valuation D out) :
    (Language.Header.settings (Rule.indexed (l := l) a u)).Implements I (f.read M) B (Plan.values es M) ↔
      u.Agrees I.external.records B.qualified (emitted a es M) :=
  iff_of_eq (congrArg (u.Agrees I.external.records B.qualified)
    (funext fun ν => funext fun δ => congrFun ((a.opening ν).eval_term _ M δ).symm (fun i => i.elim0)))

/-- At a linked step, agreement on the emitted family suffices for
the exact open source trees. All used operations, including quotations,
must be realized in the preceding reduct of the *same* model. -/
theorem sound (I : Basis D) (i : Extension w v) (b : Symbols out v) (M : Model v.frag)
    (steps : ∀ j ν, (es j ν).Realized I.inputs (M.reduct i.hom))
    (eq : u.Agrees I.external.records (b.read M).qualified (emitted a es (M.reduct i.hom))) :
    (Installed.mk _ (.settings (.indexed a u)) ts).Means I (f.read (M.reduct i.hom)) (b.read M) :=
  Installed.sound _ (es := es) ⟨steps, (implements_iff a u es I _ _).mpr eq⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed
