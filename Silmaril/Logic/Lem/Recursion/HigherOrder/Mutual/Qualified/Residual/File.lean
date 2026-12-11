module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Both parsed files have a unique solution after two unfoldings -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
open Core
open scoped Shallow

variable (isa extras : Bool) {T : TypeModel}

section
variable (M : @Model T (previous isa extras).frag) (δ : TyEnv 1)
    (hd : M.reduct (previous isa extras).data = Data.model)

include hd in
theorem step_eq : step (origin isa extras).bodies M δ = unfoldOnce δ := Proofs.step_eq isa extras M δ hd

def solution : Solution (origin isa extras).bodies M δ :=
  ⟨answer δ, fun f => by rw [step_eq isa extras M δ hd]; exact Proofs.unique δ f⟩

end

theorem generic_data : (@Elaboration.World.model (previous isa extras) T).reduct (previous isa extras).data =
    Data.model := by cases isa <;> cases extras <;> lem_rfl

def implementation : Implementation (previous isa extras) (origin isa extras).bodies where
  runtime := fun δ => solution isa extras _ δ ((previous isa extras).dataLaw (by rw [on]; rfl))
  generic := fun [_] δ => solution isa extras _ δ (generic_data isa extras)

def program := Program.uniform (origin isa extras) (implementation isa extras)

def installation : Elaboration.Installation (previous isa extras) (scope isa extras) (decl extras) pub :=
  let sub := Elaboration.Component.right (a := Classes.Adapter.rules (target isa))
    (b := rules (target isa)) (D := .unit) rfl
  (origin isa extras).install (cls isa) sub.rules (on isa extras) (program isa extras)
    (clauses isa extras) (by cases isa <;> lem_rfl)

def schedule := (jobs isa extras).dropLast ++ [Elaboration.Job.install (scope isa extras) (decl extras) pub]

theorem issued : jobs isa extras = schedule isa extras := by cases isa <;> cases extras <;> lem_rfl

def code : Elaboration.Code (start isa) (schedule isa extras) (installation isa extras).world :=
  Shallow.Checkpoint.joinCode (prelude isa extras).val.2
    (.install (installation isa extras).checked (by cases isa <;> cases extras <;> lem_rfl) (.done _))

def typed : Elaboration.TypedFile (target isa) [] (start isa) (file extras) (installation isa extras).world :=
  ⟨"Casefile", by cases extras <;> lem_rfl, rfl, by cases extras <;> decide +kernel, (layout isa extras).val.val.1,
    schedule isa extras, (issued isa extras) ▸ (layout isa extras).val.property, code isa extras,
    fun h => (h (by cases isa <;> cases extras <;> lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith (policy isa) .unit [file extras] :=
  ⟨_, .refl _, _, _, .cons (typed isa extras) (.nil _ _)⟩

theorem realized : letI := (previous isa extras).types
    (origin isa extras).Realized (development isa extras).world.runtime :=
  (origin isa extras).installed (cls isa) (program isa extras) (on isa extras)

theorem original : let v := previous isa extras
    letI := v.types
    (origin isa extras).relation ⟨v.types, v.runtime⟩ ((development isa extras).world.runtime.reduct Hom.right) :=
  (origin isa extras).installed_source (cls isa) (program isa extras) (on isa extras)

/-- Can a direct qualified call to the other public symbol be interpreted
using only the caller's rigid dictionaries? The instance table is arbitrary. -/
def Direct (i j : Fin 2) (δ : TyEnv 1) (rs : List (Classes.Entry (development isa extras).world.frag))
    (ds : @Env _ _ (previous isa extras).types δ (order extras i).domains) : Prop :=
  letI := (previous isa extras).types
  let w := (development isa extras).world
  let ref : Ref (Classes.source w.frag) 1 := ⟨_, .qualified ((order extras j).scheme (ctx sig j)) (.inr ((Layout.uniform ps sig (order extras)).lowered.symbol j)), Ty.param⟩
  ∃ v, Classes.Denotes w.runtime rs δ ((order extras i).bindings.values ds) (.global ref) (emptyEnv δ) v

theorem direct (i j : Fin 2) (δ : TyEnv 1) (rs : List (Classes.Entry (development isa extras).world.frag))
    (ds : @Env _ _ (previous isa extras).types δ (order extras i).domains) :
    Direct isa extras i j δ rs ds ↔ extras = false ∨ i = j := by
  have keys : ∀ i j, (order extras j).needs ⊆ (order extras i).needs ↔ extras = false ∨ i = j := by
    cases extras <;> decide +kernel
  exact (direct_iff (development isa extras).world.runtime _ _ (ctx sig j) (.inr ((Layout.uniform ps sig (order extras)).lowered.symbol j)) rs ds).trans (keys i j)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
