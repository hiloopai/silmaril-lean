module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Slots

/-! # The ordering datatype generated in Lem_basic_classes.thy -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Order

open Core Datatype.Adapter
open Directives.Linker.OrderingTokens (head name constructorKey)
open HOLLight (Carrier)

abbrev header (old : List TypeCtor) : Datatype.Header := ⟨head.modulePath, [head.name], 0, 0, old⟩

def group (old : List TypeCtor) : Datatype.Group (header old) :=
  ⟨fun _ => .variant [name .lt, name .eq, name .gt] fun _ => ⟨0, Fin.elim0⟩⟩

def schema (old : List TypeCtor) : Schema := ⟨_, group old⟩

/-- Indices in declaration order, unrelated to a runtime encoding of comparisons. -/
def tags : Fin 3 ≃ Ordering where
  toFun i := if i = 0 then .lt else if i = 1 then .eq else .gt
  invFun o := match o with | .lt => 0 | .eq => 1 | .gt => 2
  left_inv := by decide +kernel
  right_inv o := by cases o <;> rfl

universe u
abbrev carrier : Carrier.{u} := ⟨ULift.{u} Ordering, ⟨.up .lt⟩⟩

variable {old : List TypeCtor} {D : TypeModel} (h : (group old).Realizes D)
  (ν : Fin 0 → Nat) (δ : TyEnv 0)

abbrev Value (D : TypeModel) (ν : Fin 0 → Nat) (δ : TyEnv 0) := @Val _ D δ ((header []).self ν 0)

/-- The generated datatype is exhaustive. The nullary field vectors
carry no information. -/
def coordinates : Value D ν δ ≃ carrier.{u}.val :=
  let fields := fun i : Fin 3 => Curried.Args δ ((group old).args ν 0 i)
  letI : ∀ i, Unique (fields i) := fun _ => ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
  (h.out ν δ 0).trans ((Equiv.sigmaUnique _ fields).trans (tags.trans Equiv.ulift.symm))

theorem make (i : Fin 3) (xs : Curried.Args δ ((group old).args ν 0 i)) :
    coordinates.{u} h ν δ (h.make ν δ 0 i xs) = .up (tags i) := by
  change ULift.up (tags (h.out ν δ 0 (h.make ν δ 0 i xs)).1) = _
  erw [h.out_make]

theorem test (i : Fin 3) (x : Value D ν δ) :
    h.test ν δ 0 i x = true ↔ coordinates.{u} h ν δ x = .up (tags i) := by
  change decide ((show Fin 3 from (h.out ν δ 0 x).1) = i) = true ↔ _
  erw [decide_eq_true_iff]
  exact (tags.trans Equiv.ulift.symm).apply_eq_iff_eq.symm

/-- The scrutinee is last in the datatype combinator. -/
def caseOrdering {Y : Type u} (l e g : Y) (o : carrier.{u}) : Y :=
  match o.down with | .lt => l | .eq => e | .gt => g

/-- To check an emitted case with arbitrary result type, it is necessary
and sufficient to check the three branches on the tagged injections. -/
theorem elim_iff {X : Type} {Y : Type u} (e : X ≃ Y) (f : Value D ν δ → X) (branch : Ordering → X) :
    (coordinates h ν δ).arrowCongr e f = caseOrdering (e (branch .lt)) (e (branch .eq)) (e (branch .gt)) ↔
      ∀ o, f (h.make ν δ 0 (tags.symm o) (fun i : Fin 0 => i.elim0)) = branch o := by
  rw [funext_iff]
  apply Equiv.ulift.forall_congr
  rintro ⟨_ | _ | _⟩ <;> exact e.injective.eq_iff

/-- The defining conditional of Lem's ordering_cases. Its scrutinee is first. -/
def cases {X : Type} (x : Value D ν δ) (l e g : X) : X :=
  if h.test ν δ 0 (0 : Fin 3) x then l else if h.test ν δ 0 (1 : Fin 3) x then e else g

theorem cases_eq {X : Type} {Y : Type u} (e : X ≃ Y) :
    (coordinates h ν δ).arrowCongr (e.arrowCongr (e.arrowCongr (e.arrowCongr e))) (cases h ν δ) =
      (fun o l m g => caseOrdering l m g o) := by
  funext o l m g; dsimp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Function.comp_apply]
  simp only [cases, test.{u}, Equiv.apply_symm_apply]
  rcases o with ⟨_ | _ | _⟩ <;> simp [caseOrdering, tags]

variable {w : Elaboration.World} (E : Variant.Exported w (schema old)) (o : Ordering)

theorem installed {z : w.frag.Const (scheme (group old) 0 (tags.symm o))}
    (found : w.lookup (constructorKey o) = some ⟨_, z⟩) :
    coordinates.{u} E.layout anchor δ (w.runtime _ z δ) = .up o := by
  have op := E.atSymbol (i := (0 : Fin 1)) (c := tags.symm o) (x := name o) rfl (by cases o <;> rfl) found δ (fun i : Fin 0 => i.elim0)
  exact (congrArg (coordinates E.layout anchor δ) op).trans
    ((make _ _ _ _ _).trans (congrArg ULift.up (tags.apply_symm_apply o)))

variable {n : Nat} {l : Lem.ToHOL.Layout n} {θ : TyEnv n} {N : HOLLight.Model.{u} l.sig}

theorem encoded {z : w.frag.Const (scheme (group old) 0 (tags.symm o))}
    (found : w.lookup (constructorKey o) = some ⟨_, z⟩)
    (e : Lem.ToHOL.AtomEquiv w.types l θ N) (ρ : HOLLight.TypeValuation.{u}) (σ : Fin 0 → Ty n) :
    letI := w.types
    let r := Ref.mk _ z σ
    ∀ (h : Lem.ToHOL.Covers l.types r.type) (read : (HOLLight.Value N ρ (ty l.types r.type)).val ≃ carrier.{u}.val),
      (e.encode ρ r.type h).trans read = coordinates E.layout anchor (Variant.params r θ) →
      e.encode ρ r.type h (r.eval w.runtime θ) = read.symm (.up o) := by
  let _ := w.types; intro r h read ok; apply read.injective
  rw [read.apply_symm_apply]
  exact (DFunLike.congr_fun ok (r.eval w.runtime θ)).trans (installed (Variant.params r θ) E o found)

end Silmaril.Logic.Lem.ToIsabelle.Basic.Order
