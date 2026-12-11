module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Core.Curried.Thms

/-! # A typed unnamed basis for prover collection primitives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration

variable {D : TypeModel} (lib : Supply D)

inductive Sym : Scheme → Type where
  | op (o : Op) (h : (lib o).isSome) : Sym o.profile.lower

def fragment : Fragment := ⟨Sym lib⟩

/-- Different operations can share a scheme. Compare the operation tags
without inspecting any implementation or its availability proof. -/
def Sym.same? : {s t : Scheme} → (x : Sym lib s) → (y : Sym lib t) → Option (PLift (HEq x y))
  | _, _, .op a _, .op b _ => if eq : a = b then some ⟨by cases eq; rfl⟩ else none

def symbolEq : (fragment lib).SymbolEq := fun _ x y =>
  (Sym.same? lib x y).map fun e => ⟨eq_of_heq e.down⟩

theorem symbolEq_iff (s) (x y : Sym lib s) : (symbolEq lib s x y).isSome ↔ x = y := by
  constructor
  · exact fun h => ((symbolEq lib s x y).get h).down
  · rintro rfl; cases x; simp [symbolEq, Sym.same?]

/-- The prefix is preserved even when prover operations do not use
the implementation comparisons stored in the dictionaries. -/
def lift (o : Op) (f : o.Value D) (δ : TyEnv o.profile.plain.arity) :
    Val δ o.profile.lower.body :=
  Curried.curry δ (o.profile.domains Ty.param) o.profile.plain.body (fun _ => f δ)

theorem lift_apply (o : Op) (f : o.Value D) (δ : TyEnv o.profile.plain.arity)
    (ds : Env δ (o.profile.domains Ty.param)) :
    Curried.uncurry δ _ _ (lift o f δ) ds = f δ :=
  Curried.uncurry_curry δ _ _ _ ds

def model : Model (fragment lib)
  | _, .op o h => lift o ((lib o).get h)

def body (o : Op) (h : (lib o).isSome) : Body (fragment lib) o.profile.lower :=
  (Ref.mk o.profile.lower (.op o h) Ty.param : Ref (fragment lib) _).term (Ty.subst_id _)

theorem body_value (o : Op) (h : (lib o).isSome) (δ : TyEnv o.profile.plain.arity) :
    (body lib o h).value (model lib) δ = lift o ((lib o).get h) δ :=
  eq_of_heq (Ref.eval_term (Ref.mk _ (.op o h) Ty.param : Ref (fragment lib) _)
    (Ty.subst_id _) (model lib) δ (fun i => i.elim0))

def Realized (o : Op) (f : o.Value D) (v : Frame) : Prop :=
  ∃ (hd : v.types = D) (c : v.frag.Const o.profile.lower),
    v.lookup o.slot.key = some ⟨_, c⟩ ∧ ∀ δ, v.runtimeAt hd _ c δ = lift o f δ

private theorem runtime_extend {w : World} (h : w.types = D) (k : Key) (q : Scheme) (u : Body w.frag q) :
    (w.extend k q u).runtimeAt h = @Definitions.extend D _ _ (define u) (w.runtimeAt h) := by
  cases h; rfl

theorem realize {w : World} {hd : w.types = D} (i : Pattern.Includes (w.runtimeAt hd) (model lib))
    (o : Op) (h : (lib o).isSome) :
    Realized o ((lib o).get h) (w.extend o.slot.key o.profile.lower ((body lib o h).map i.hom)).frame := by
  refine ⟨hd, Sum.inr Single.fresh, ite_eq_left rfl, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (runtime_extend hd o.slot.key _ _) _) _) δ).trans
    ((i.eval δ (body lib o h) _).trans (body_value lib o h δ))

theorem Realized.map {o : Op} {f : o.Value D} {w v : World} (h : Realized o f w.frame)
    (e : Extension w v) : Realized o f v.frame := by
  obtain ⟨hd, c, found, law⟩ := h
  refine ⟨e.types_eq.trans hd, e.hom _ c, e.lookup found, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (e.runtimeAt_reduct hd) _) c) δ).trans (law δ)

end Silmaril.Logic.Lem.Library.Collections
