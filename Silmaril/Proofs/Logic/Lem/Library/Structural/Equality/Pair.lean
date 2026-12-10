module

public import Silmaril.Logic.Lem.Library.Structural.Equality.Defs
public import Silmaril.Logic.Lem.Inference.Thms
public import Silmaril.Logic.Lem.Core.Library.Thms

/-! # Inference of the paired scrutinee of Lem's nominal equality functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Equality.Proofs.Pair
open Core

variable {n d : Nat} {F : Fragment} {D : TypeModel}

def expr (f : Hom Data.fragment F) : Inference.Expr F (d+2) :=
  .app (.app (.global (f _ Data.Sym.pair)) (.var 1)) (.var 0)

/-- The lowering of the paired match uses the argument vectors recovered
by inference. They need not be definitionally the declared vectors. -/
def inferred {k} (a : Ty n) (i : Fin 2) : Option (Fin k → Ty n) := do
  let p ← Inference.infer (fun _ => a) (expr (d := 0) (Hom.id _))
  let .prod x y := Inference.Pattern.decode Ty.param (fun _ => .bool) p.type | none
  let .named c _ ts := if i.val = 0 then x else y | none
  if e : c.arity = k then return fun j => ts (j.cast e.symm) else none

def ctx (Γ : Ctx n d) (a : Ty n) := (Γ.push a).push a

variable (Γ : Ctx n d) (a : Ty n) (M : @Model D F) (f : Hom Data.fragment F)
  (δ : TyEnv n) (ρ : Env δ Γ) (x y : Val δ a)

def evalAt (b c : Ty n) (ok : (Inference.check (ctx Γ a) (expr f) (.prod b c)).isSome) :
    @Val _ D δ b × @Val _ D δ c :=
  ((Inference.check (ctx Γ a) (expr f) _).get ok).eval M δ ((ρ.push x).push y)

theorem eval_eq (std : M.reduct f = Data.model)
    (ok : (Inference.check (ctx Γ a) (expr f) (.prod a a)).isSome) :
    evalAt Γ a M f δ ρ x y a a ok = (x, y) := by
  let pair : Term F (ctx Γ a) (.prod a a) :=
    .app (.app ((Data.pair a a).map f) (.var 1)) (.var 0)
  have un := ((Inference.check_isSome_iff _ _ _).mp ok).2
  have eq := (Inference.check_eq_some_iff (e := expr f) pair).mpr ⟨rfl, un⟩
  have p := Option.some.inj ((Option.some_get ok).trans eq)
  unfold evalAt
  rw [p]
  change ((Data.pair a a).map f).eval M δ ((ρ.push x).push y) x y = _
  erw [Term.eval_map, std, Data.eval_pair]

variable {r : Elaboration.Rules} {ss : Elaboration.Sources}
  (q : Elaboration.SourceDevelopmentWith r D ss)
  {k : Nat} (ty : (Fin k → Ty n) → Ty n) (arg : Fin k → Ty n)
  (ps : Fin 2 → Fin k → Ty n)

def checked : Bool :=
  (Inference.check (ctx Γ (ty arg)) (expr q.development.world.data) (.prod (ty (ps 0)) (ty (ps 1)))).isSome

abbrev Rows :=
  ∀ (p : Fin 2 → Fin k → Ty n), p = (fun _ => arg) → @Val _ D δ (ty (p 0)) → @Val _ D δ (ty (p 1)) → Bool

variable (e : ps = fun _ => arg) (ok : checked Γ q ty arg ps)
  (rows : Rows (D := D) δ ty arg) (l z : Val δ (ty arg))

/-- Isolate the computed scrutinee before substituting the recovered vectors. -/
def run : Bool :=
  let w := q.development.world
  let p := evalAt Γ (ty arg) (w.runtimeAt q.development.files.extension.types_eq)
    w.data δ ρ l z (ty (ps 0)) (ty (ps 1)) ok
  rows ps e p.1 p.2

theorem data {w : Elaboration.World} (hr : w.rules = some r) (hd : w.types = D) :
    (w.runtimeAt hd).reduct w.data = Data.model := by
  subst D; exact w.dataLaw (by simp [hr])

theorem run_eq : run Γ δ ρ q ty arg ps e ok rows l z = rows (fun _ => arg) rfl l z := by
  subst ps; unfold run
  have std := data (r := r) q.development.files.extension.rules_eq q.development.files.extension.types_eq
  dsimp only; erw [eval_eq _ _ _ _ _ _ _ _ std]

end Silmaril.Logic.Lem.Library.Structural.Equality.Proofs.Pair

namespace Silmaril.Logic.Lem.Library.Structural.Equality.Proofs

open Lists.Equality

theorem transport {A B : Type} (r : A ≃ B) (f : A → A → Bool) (g : B → B → Bool)
    (eq : ∀ x y, g (r x) (r y) = f x y) : Structural g ↔ Structural f := by
  constructor
  · intro h x y
    rw [← eq, h, r.injective.eq_iff]
  · intro h x y
    obtain ⟨a, rfl⟩ := r.surjective x
    obtain ⟨b, rfl⟩ := r.surjective y
    rw [eq, h, r.injective.eq_iff]

end Silmaril.Logic.Lem.Library.Structural.Equality.Proofs
