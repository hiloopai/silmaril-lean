module

public import Silmaril.Logic.Lem.ToHOL.Representation.Examples
public import Silmaril.Logic.Lem.Core.Examples
public import Silmaril.Logic.Lem.Core.Families.Examples
public import Silmaril.Logic.HOLLight.Check.Thms

/-! # Specialization, a kernel proof, and failure of unrestricted coverage -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL.Examples

open Core
open Institution.Metatheory.HOL (room Derivable Seq)
open CategoryTheory (Discrete)

-- Exercise the actual emitted syntax for two instances of length under nested binders.
example : (term Core.Examples.both).typeOf? (layout Core.Examples.both).sig [] =
    some (.arr (.app 0 []) (.arr (.app 1 []) (.app 2 []))) :=
  (HOLLight.Tm.typeOf?_eq_some_iff _ _ _ _).mpr (checked Core.Examples.both).typing

open Core.Examples.Families (vectorTy)

example : ty [vectorTy 2, vectorTy 3] (vectorTy 2) ≠
    ty [vectorTy 2, vectorTy 3] (vectorTy 3) := by
  intro h
  have eq := ty_inj (by simp [Covers, atoms, vectorTy, Ty.specialize])
    (by simp [Covers, atoms, vectorTy, Ty.specialize]) h
  exact (by decide : vectorTy 2 ≠ vectorTy 3) eq

/-- An explicit phantom parameter. Its value cannot be reconstructed from
the result type of the constant. -/
abbrev flag : Scheme := ⟨1, .bool⟩
inductive Symbol : Scheme → Type where
  | flag (tag : Bool) : Symbol flag

def flags : Fragment := ⟨Symbol⟩
def ref (tag : Bool) : Ref flags 1 := ⟨flag, .flag tag, Ty.param⟩
def test (tag : Bool) : Term flags (Fin.elim0 : Ctx 1 0) .bool := .global (ref tag)

def table : Layout 1 := makeLayout [] [ref true, ref true]
def bind (tag : Bool) : Binding flags table := ⟨[ref true, ref tag], rfl⟩

theorem fitsTable : Fits table.types (Fin.elim0 : Ctx 1 0) [] := Fits.empty fun i => i.elim0

theorem first (tag : Bool) : Represents (bind tag) 0 (test true) (.const (.user 0 [])) :=
  .global rfl

theorem second (tag : Bool) : Represents (bind tag) 0 (test tag) (.const (.user 1 [])) :=
  .global rfl

def s₀ : Seq table.sign := (first true).sequent fitsTable
def s₁ : Seq table.sign := (second true).sequent fitsTable

theorem agree {tm : TypeModel} (M : Model flags) (δ : TyEnv 1) :
    (room table.sign).Sat (Discrete.mk ((bind true).model M δ)) s₀ ↔
    (room table.sign).Sat (Discrete.mk ((bind true).model M δ)) s₁ :=
  ((first true).sat_iff fitsTable M δ).trans ((second true).sat_iff fitsTable M δ).symm

def values : @Model TypeModel.unit flags
  | _, .flag tag, _ => tag

def assignment (v : Bool) : TyEnv 1 := fun _ => ⟨Bool, v⟩

def separating : HOLLight.Model.{0} table.sig := (bind false).model values (assignment false)

theorem separates :
    (room table.sign).Sat (Discrete.mk separating) s₀ ∧
    ¬ (room table.sign).Sat (Discrete.mk separating) s₁ :=
  ⟨((first false).sat_iff fitsTable values _).mpr fun _ => rfl,
    fun h => Bool.false_ne_true (((second false).sat_iff fitsTable values _).mp h fun i => i.elim0)⟩

/-- Even allowing the type interpretation and assignment to vary cannot
cover the separating model with the original linkage. -/
theorem outside_image (M : Interpretation flags) (δ : TyEnv 1) :
    (bind true).model M.terms δ ≠ separating := by
  intro h
  have a := agree M.terms δ
  rw [h] at a
  exact separates.2 (a.mp separates.1)

theorem unrestricted_fails : ¬ (room.{0} table.sign).Entails {s₀} s₁ :=
  fun h => separates.2 (h (Discrete.mk separating) fun _ hs => hs ▸ separates.1)

theorem induced_entails :
    (family.plain.room flags).Entails {family.atBinding (bind true) s₀}
      (family.atBinding (bind true) s₁) :=
  fun M h δ => (agree M.terms δ).mp (h _ rfl δ)

theorem no_coverage : ¬ family.CoversTheories (bind true) := by
  intro hc
  apply unrestricted_fails
  apply (family.entails_at_iff hc {s₀} s₁).mpr
  exact fun M hM => induced_entails M (fun _ hp => hM _ ⟨s₀, rfl, hp.symm⟩)

/-- This allowed Lem model distinguishes two points on the very same type. -/
noncomputable def sensitive : @Model TypeModel.unit flags
  | _, .flag _, δ => @decide (δ 0 = ⟨Bool, true⟩) (Classical.propDecidable _)

theorem detects_point (v : Bool) :
    s₀.shallow ((bind true).model sensitive (assignment v)) ↔ v = true := by
  rw [s₀, (first true).shallow_iff]
  classical
  change (∀ _ : @Env _ _ TypeModel.unit (assignment v) Fin.elim0,
    decide ((⟨Bool, v⟩ : HOL.Pointed) = ⟨Bool, true⟩) = true) ↔ _
  constructor
  · intro h
    exact eq_of_heq (HOL.Pointed.mk.inj (of_decide_eq_true (h fun i => i.elim0))).2
  · rintro rfl _
    exact decide_eq_true rfl

/-- The hypothesis is a universally closed scheme instance. The conclusion
passes it through a local binder. Both use the first slot. -/
def viaLet := (test true).letIn (.var 0)

theorem asLet :
    Represents (bind true) 0 viaLet (.app (.lam .bool (.bvar 0)) s₀.concl) :=
  .app (.lam (List.nil_subset _) (.var 0)) (first true)

theorem betaProof : Derivable table.sign {s₀} (asLet.sequent fitsTable) := by
  right
  refine ⟨[s₀.concl], fun _ ha => ⟨s₀, rfl, rfl, (List.mem_singleton.mp ha).symm⟩, ?_⟩
  have hb : HOLLight.HasType table.sig [.bool] (.bvar 0) .bool := .bvar rfl trivial
  have beta := HOLLight.Derives.generalBeta (theory := [s₀.concl]) hb s₀.typing
  exact beta.symm.eqMp (.axiom (List.mem_singleton_self _) s₀.typing)

theorem borrowed : (Core.plain.room flags).Entails {(test true).close} viaLet.close :=
  asLet.entails_of_derivable fitsTable (Δ := {s₀})
    (fun _ hs => ⟨_, _, _, _, first true, fitsTable, rfl, (Set.mem_singleton_iff.mp hs).symm⟩) betaProof

end Silmaril.Logic.Lem.ToHOL.Examples
