module

public import Silmaril.Logic.Lem.Classes.Adapter.Context
public import Silmaril.Logic.Lem.Classes.Dictionary.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core
open Elaboration (World Extension Key)

variable {w v z : World}

theorem table_unique {ps : List (Key × Profile)} {rs ts : List (Entry w.frag)}
    (hr : Installed w ps rs) (ht : Installed w ps ts) : rs = ts := by
  induction hr generalizing ts with
  | nil => cases ht; rfl
  | cons k r h _ ih =>
    cases r
    cases ht with
    | cons _ t he hy =>
      cases t
      have hh := Option.some.inj (h.symm.trans he)
      cases hh
      rw [ih hy]

theorem installed (k : Key) (s : Core.Scheme) (t : Body w.frag s)
    (ext : Extension (w.extend k s t) v) :
    ∃ c : v.frag.Const s, v.lookup k = some ⟨s, c⟩ ∧
      ∀ δ, v.runtimeAt ext.types_eq s c δ = @Term.value _ w.types _ _ w.runtime t δ := by
  let r : Elaboration.Entry (w.extend k s t).frag := ⟨s, .inr .fresh⟩
  have he : (w.extend k s t).lookup k = some r := by simp [r, World.extend]
  refine ⟨ext.hom s r.2, ext.lookup he, fun δ => ?_⟩
  exact congrFun (congrFun (congrFun ext.runtime_reduct s) r.2) δ

variable {T : TypeModel} {F : Fragment}

private theorem transport {n d} {Γ : Ctx n d} {a b : Ty n} (eq : a = b)
    (t : Term F Γ a) (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) :
    (eq ▸ t : Term F Γ b).eval M δ ρ = eq ▸ t.eval M δ ρ := by cases eq; rfl

/-- The installed selector projects exactly its field. -/
theorem selector_eval (c : Class) (i : c.Field) (ops : Hom Data.fragment F)
    (M : Model F) (hm : M.reduct ops = Data.model) (δ : TyEnv 1) (ds : Val δ (c.dict (.param 0))) :
    (c.selector i ops).value M δ ds =
      (c.field_param i ▸ Dictionary.get δ ds i : Val δ (c.methods.get i).2) := by
  unfold Class.selector Term.value
  simp only [Term.eval]
  erw [transport, Dictionary.project_eval M δ _ ops hm]; rfl

private theorem extension {c : Class} {is : List c.Field} (h : Projections c w is v) :
    Nonempty (Extension w v) := by
  induction h with
  | nil => exact ⟨.id _⟩
  | cons w i fresh _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨.comp (.add w _ _ (c.selector i w.data) fresh) e⟩

theorem projections {c : Class} {is : List c.Field} (h : Projections c w is v)
    (enabled : w.rules.isSome) (ext : Extension v z) (i : c.Field) (hi : i ∈ is) :
    letI := w.types
    ∃ (e : z.types = w.types) (sym : z.frag.Const (c.signature i).lower),
      z.lookup (methodKey c i) = some ⟨_, sym⟩ ∧
      ∀ (δ : TyEnv 1) (ds : Val δ (c.dict (.param 0))),
        z.runtimeAt e _ sym δ ds =
          (c.field_param i ▸ Dictionary.get δ ds i : Val δ (c.methods.get i).2) := by
  induction h with
  | nil => cases hi
  | cons w j _ h ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · obtain ⟨f⟩ := extension h
      obtain ⟨sym, hl, hs⟩ := installed _ _ _ (f.comp ext)
      refine ⟨(f.comp ext).types_eq, sym, hl, fun δ ds => ?_⟩
      exact (congrFun (hs δ) ds).trans (selector_eval _ _ _ _ (w.dataLaw enabled) δ ds)
    · exact ih enabled ext hm

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
