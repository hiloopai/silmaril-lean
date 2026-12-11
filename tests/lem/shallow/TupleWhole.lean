module

public import AST
public import Inputtuple
public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Shallow.Manual
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # All open claims of the unchanged Bool, Basic_classes and Tuple files -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.TupleClaims.Whole
open Core Elaboration
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def inputs := [AST.fbool, AST.fbasic_classes, cert_tuple.ast]
variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
def prepared := success (Standard.prepare t inputs (some Standard.fullPredicates))
  (by rcases ht with rfl | rfl <;> lem_rfl)

def result :=
  let p := (prepared t ht).val
  linkFilesWith p.rules p.types p.hooks inputs

def dict (A : Type) := (A → A → Bool) × (A → A → Bool) × Bool

def reconstruct : Prop :=
  ∀ (δ : TyEnv 2) (_ : dict (δ 0).carrier) (_ : dict (δ 1).carrier)
    (v : (δ 0).carrier × (δ 1).carrier),
    Manual.cmp ⟨_, ((δ 0).point, (δ 1).point)⟩ v (v.1, v.2) = true

def curryUncurry : Prop :=
  ∀ (δ : TyEnv 3) (_ : dict (δ 2).carrier)
    (f : (δ 0).carrier × (δ 1).carrier → (δ 2).carrier) (xy : (δ 0).carrier × (δ 1).carrier),
    Manual.cmp (δ 2) (Function.uncurry (Function.curry f) xy) (f xy) = true

def uncurryCurry : Prop :=
  ∀ (δ : TyEnv 3) (_ : dict (δ 2).carrier)
    (f : (δ 0).carrier → (δ 1).carrier → (δ 2).carrier) (x : (δ 0).carrier) (y : (δ 1).carrier),
    Manual.cmp (δ 2) (Function.curry (Function.uncurry f) x y) (f x y) = true

theorem reconstruct_holds : reconstruct := fun _ _ _ _ => (Manual.cmp_iff ..).mpr rfl
theorem curryUncurry_holds : curryUncurry := fun _ _ _ _ => (Manual.cmp_iff ..).mpr rfl
theorem uncurryCurry_holds : uncurryCurry := fun _ _ _ _ _ => (Manual.cmp_iff ..).mpr rfl

def expected : List ClaimView :=
  [⟨["Tuple", "fst_snd"], 38, 2, 3, reconstruct⟩,
   ⟨["Tuple", "curry_uncurry"], 70, 3, 3, curryUncurry⟩,
   ⟨["Tuple", "uncurry_curry"], 71, 3, 4, uncurryCurry⟩]

def keys := expected.map ClaimView.key
def keep {w : World} (q : Obligation w) := q.concrete?.isNone || keys.contains q.key

def inspect {t reg w fs} (b : Build t reg w fs) :=
  (b.obligations.length, b.claims.length, (b.files.jobs.filter Standard.foreignSite).length, curriedViews b keep)

def evidence := (result t ht).toOption.map inspect =
  some (41, 38, if t == .hol then 8 else 6, expected)

end
end Silmaril.Logic.Lem.Shallow.TupleClaims.Whole
