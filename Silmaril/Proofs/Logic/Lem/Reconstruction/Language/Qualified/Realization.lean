module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Construction
import Silmaril.Logic.Lem.Core.Library.Thms
import Silmaril.Logic.Lem.Classes.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Proofs
open Core Elaboration
open Pattern (Locals)
variable {g : Store} {ns : Namespace} {ps : List String} {ws : Widths}
    {b : Binding} {l : Locals ps.length} {x : String} {a : Ty ps.length}
    {D : TypeModel} {δ : TyEnv ps.length}

theorem holds_denote (body : Body g ns ps ws l b x a) (obs : @Patterns.Ops D _ δ)
    (ρ : Env δ l.ctx) (rhs : body.demand.Value (D := D)) :
    body.Holds obs ρ rhs (body.denote obs ρ rhs) := by
  cases body with
  | value => rfl
  | function =>
    intro xs σ hit
    simp only [Body.denote, Curried.uncurry_curry, hit]; rfl

variable {F : Fragment} (M : Model F) (data : Hom Data.fragment F) (hd : M.reduct data = Data.model)

include hd
theorem tail_pack {n k d : Nat} {Γ : Ctx n d} {ts : Ctx n k} (δ : TyEnv n) (ρ : Env δ Γ)
    (xs : ∀ i, Term F Γ (ts i)) :
    tail (δ := δ) (ts := ts) ((Classes.Dictionary.pack data xs).eval M δ ρ) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Classes.Dictionary.pack, Classes.Dictionary.type, Term.eval, tail]
    rw [Term.eval_map, hd, Data.eval_pair]
    exact ih (fun i => xs i.succ)

theorem selectors {c : Classes.Class} (f : Hom (fragment g) F)
    (h : ∀ i : c.Field, ∃ seen, M _ (f _ (.method c i seen)) = (c.selector i data).value M) :
    Selectors c (M.reduct f) := by
  intro i; obtain ⟨seen, hi⟩ := h i
  exact ⟨seen, fun δ x => (congrFun (congrFun hi δ) x).trans (c.selector_eval i data M hd δ x)⟩

omit hd

theorem packed {n k} {ts : Ctx n k} (δ : TyEnv n) (xs : @Env _ _ D δ ts) :
    tail (δ := δ) (ts := ts) (pack xs) = true ∧ ∀ j, Classes.Dictionary.get δ (pack xs) j = xs j := by
  induction k with
  | zero => exact ⟨rfl, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨t, ok⟩ := ih (Fin.tail xs)
    refine ⟨t, ?_⟩
    intro j
    cases j using Fin.cases
    · rfl
    · exact ok _

private theorem cast_back {n : Nat} (δ : TyEnv n) {a b : Ty n} (h : a = b) (v : @Val _ D δ b) :
    (h ▸ (h.symm ▸ v : Val δ a) : Val δ b) = v := by cases h; rfl

private theorem cast_at {n : Nat} (δ : TyEnv n) {a b r : Ty n} (h : a = b)
    (v : @Val _ D δ (.arr b r)) (x : Val δ b) :
    ((congrArg (fun t => Ty.arr t r) h ▸ (h.symm ▸ v : Val δ (.arr a r))) : Val δ (.arr b r)) x = v x := by
  cases h; rfl

theorem value_rows {d all live} (xs : Rows g ns d ps l all live) (obs : @Patterns.Ops D _ δ)
    (ρ : Env δ l.ctx) (ops : xs.plan.Value (D := D)) : xs.Holds obs ρ ops (xs.value obs ρ ops) := by
  unfold Rows.value Rows.Holds
  constructor
  · exact (packed ..).1
  · intro j
    rw [(packed ..).2 j]
    erw [cast_back]
    exact holds_denote _ _ _ _

variable {out : Store} {t : Surface.Target} {s : Scope} {d : Surface.Decl} {pub : Publication} {plan : Plan d}

theorem equation {u : Spec} (body : u.Body g s b x) (obs : Observe D)
    (rhs : body.demand.Value (D := D)) (N : Model (fragment out)) (c : Slot out u.qualified.lower)
    (eq : N _ c = u.value body obs rhs) : u.Equation body obs rhs N c := by
  intro δ ds
  rw [eq]
  unfold Spec.value
  erw [Curried.uncurry_curry]
  exact holds_denote _ _ _ _

theorem implication (r : Rule t g s d pub out plan) (obs : Observe D) (before : Model (fragment g))
    (after : Model (fragment out)) (ops : plan.Value (D := D)) (h : r.Realized obs before after ops) :
    r.Means obs before after ops := by
  cases r with
  | cls c =>
    intro i
    obtain ⟨seen, hi⟩ := h i
    refine ⟨seen, fun δ x => ?_⟩
    exact (congrFun (congrFun hi δ) x).trans (Classes.Class.selector_eval _ i _ _ rfl δ x)
  | lengthClass c =>
    intro i hi
    obtain ⟨seen, he⟩ := h i hi
    refine ⟨seen, fun w δ x => ?_⟩
    have hw := he w
    erw [hw, c.selector_correct i]
    exact cast_at δ (Numeric.Class.erase_dictionary c.type (fun _ => w)) (fun x => Classes.Dictionary.get δ x i) x
  | instanceDef a rows =>
    obtain ⟨reg, same, eq⟩ := h
    refine ⟨reg, same, fun δ ds => ?_⟩
    rw [eq]
    unfold Instance.value
    erw [Curried.uncurry_curry]
    exact value_rows _ _ _ _
  | lengthInstance a rows =>
    obtain ⟨reg, seen, eq⟩ := h
    refine ⟨reg, seen, fun δ => ?_⟩
    rw [eq δ]
    exact value_rows _ _ _ _
  | spec | sizeSpec => exact True.intro
  | value | replacement =>
    obtain ⟨reg, eq⟩ := h
    exact ⟨reg, equation _ _ _ _ _ eq⟩
  | sizeValue =>
    obtain ⟨reg, eq⟩ := h
    refine ⟨reg, fun ν δ ds => ?_⟩
    dsimp only
    erw [eq ν δ, sizeValue, Curried.uncurry_curry]
    exact holds_denote _ _ _ _

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Proofs
