module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Defs

/-! # Installed scalar carriers and the unique original numeral dictionary -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Proofs
open Core Elaboration
open Classes.Adapter (numeralClass conversion dictionaries)

variable {w : World} {ns : Namespace} {base : TypeModel} {hd : w.types = Library.Scalar.types base}
  {lib : Library.Adapter.Imports base w hd} {ctx : Classes.Adapter.Context} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {δ : TyEnv ps.length}
  {ρ : @Env _ _ (Library.Scalar.types base) δ Γ}

variable {M : @Model (Library.Scalar.types base) w.frag}

theorem unique {v v'} (h : Selects ctx M ls δ ρ a v) (h' : Selects ctx M ls δ ρ a v') :
    v = v' := by
  obtain ⟨rs, hr, p, hp, ev⟩ := h
  obtain ⟨rs', hr', p', hp', ev'⟩ := h'
  cases hr.unique hr'
  cases hp.unique hp'
  exact Option.some.inj (ev.symm.trans ev')

theorem number {k} {u : Term w.frag Γ a} (h : Classes.Adapter.Converted ctx ns lib (dictionaries ls Γ) k u)
    (δ : TyEnv ps.length) (ρ : @Env _ _ (Library.Scalar.types base) δ Γ) :
    letI := Library.Scalar.types base
    M.reduct (embed lib) = Library.Scalar.model base → M.reduct w.data = Data.model →
      u.eval M δ ρ = numeral k δ ρ (available M h δ ρ) := by
  let _ := Library.Scalar.types base
  intro scalar data
  have ⟨_, _, rs, hr, p, dict, hp, made, eq⟩ := h
  have sel : Selects ctx M ls δ ρ a (dict.eval M δ ρ) :=
    ⟨rs, hr, p, hp, (dictionaries ls Γ).eval_env (M := M) ρ ▸ made.interpret ρ⟩
  unfold numeral
  rw [← unique sel (available M h δ ρ).choose_spec, eq]
  erw [Library.Adapter.applyNumeral, Term.eval, Term.eval_map, scalar,
    Classes.Dictionary.project_eval M δ ρ _ data]
  rfl

theorem realizes_model (δ : TyEnv ps.length) :
    letI := Library.Scalar.types base
    M.reduct (embed lib) = Library.Scalar.model base → M.reduct w.data = Data.model →
      Realizes (X := Form lib ctx ns ps) M δ code ready (meaning M δ) := by
  let _ := Library.Scalar.types base
  intro scalar data q n qs tag ts _
  cases tag with
  | number u h => exact funext (fun ρ => number h δ ρ scalar data)
  | unit | bit | char | string =>
    funext ρ
    simp only [code, Term.eval_map, scalar]
    rfl

theorem realizes (on : w.rules.isSome) (δ : TyEnv ps.length) :
    letI := Library.Scalar.types base
    Realizes (X := Form lib ctx ns ps) (w.runtimeAt hd) δ code ready (meaning (w.runtimeAt hd) δ) := by
  let _ := Library.Scalar.types base
  have data {D : TypeModel} (h : w.types = D) : @Model.reduct D _ _ w.data (w.runtimeAt h) = @Data.model D := by
    cases h
    exact w.dataLaw on
  intro q n qs tag cs ok
  exact realizes_model δ lib.scalar.agrees (data hd) tag cs ok

theorem licensed {r : Rules} {target D} (hr : w.rules = some r)
    (scalar : (Library.Adapter.rules target base).Included r)
    (cls : Component (Classes.Adapter.rules target) r D)
    (hc : ctx = (Classes.Adapter.inventory (cls.readNotes hr) ns).context) :
    Licensed w ns (X := Form lib ctx ns ps) code ready := by
  let _ := Library.Scalar.types base
  intro q n qs op ts _ _
  have eval (δ : TyEnv ps.length) (ρ : Env δ q.ctx) :=
    congrFun (realizes (by simp [hr]) δ op ts trivial) ρ
  have rule : r.expression w.frame ns ps q.locals q.ctx q.node q.type (code op ts) := by
    cases op with
    | number u h => exact cls.rules.2.1 _ _ _ _ _ _ _ _ (.numeral w hr cls.notes lib (hc ▸ h))
    | unit => exact scalar.2.1 _ _ _ _ _ _ _ _ ⟨hd, .unit eval⟩
    | bit => exact scalar.2.1 _ _ _ _ _ _ _ _ ⟨hd, .bit eval⟩
    | string => exact scalar.2.1 _ _ _ _ _ _ _ _ ⟨hd, .string eval⟩
    | @char ls Γ raw k fits =>
      exact scalar.2.1 _ _ _ _ _ _ _ _ ⟨hd, .char fun δ ρ =>
        (congrArg UInt8.toNat (eval δ ρ)).trans (Library.Scalar.char_exact (Γ := Γ) raw k fits).2⟩
  have h := (Checked.adapt (code op ts) hr rule).lowers
  simp only [Checked.adapt, Term.map_id] at h
  exact h

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Proofs
