module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims

/-! # Discharging native operation instances by constructor equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core
variable {D : TypeModel} {F : Fragment}

/-- Read one operation at a time. A backend need not supply a Core
model at all schemes and type assignments. -/
abbrev Instances (D : TypeModel) (F : Fragment) :=
  (x : Ref F 0) → @Val _ D Fin.elim0 x.type

def Instances.ofModel (K : @Model D F) : Instances D F := fun x => x.eval K Fin.elim0

abbrev Instances.agrees (read : Instances D F) (M : @Model D F) (x : Ref F 0) :=
  read x = x.eval M Fin.elim0

/-- It suffices to check the candidate on every constructor. The
embedding can change the argument order without losing information.
Earlier rows establish the constructor interpretation and exhaustiveness. -/
def Equation.byCases {A X Y : Type} (e : X ≃ A)
    (read : Instances D F) (M : @Model D F) (x : Ref F 0)
    (uses : List (Ref F 0)) (make : A → X)
    (ctors : (∀ r ∈ uses, read.agrees M r) → make = e.symm)
    (inspect : @Val _ D Fin.elim0 x.type ↪ (X → Y))
    (rhs : (A → X) → A → Y)
    (src : ∀ a, inspect (x.eval M Fin.elim0) (e.symm a) = rhs e.symm a) :
    Equation (read.agrees M) where
  lhs := x
  uses := uses
  holds := ∀ a, inspect (read x) (make a) = rhs make a
  local_iff h := by
    rw [ctors h]
    exact ⟨fun f => inspect.injective (e.symm.surjective.injective_comp_right
      (funext fun a => (f a).trans (src a).symm)), fun eq => by rw [eq]; exact src⟩

section HOL4
open HOL4.FromLem

variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
  (g : Globals B F S 0) (K : HOL4.Model S)
  (std : @HOL4.FromLem.Standard _ D B K.families)

/-- Read the deep operation at the actual instance under the current binders. -/
noncomputable def Instances.hol4 (Δ : List (HOL4.Ty O 0))
    (η : HOL4.Env K.families (Δ.map (HOL4.Fam.subst Fin.elim0))) : Instances D F :=
  fun x => cast (by
    rw [value_ty std, show params K.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0])
    (((g Δ x).subst Fin.elim0).denote K η)

theorem Instances.hol4_iff (M : @Model D F) (x : Ref F 0) :
    (∀ Δ η, (Instances.hol4 g K std Δ η).agrees M x) ↔ Globals.AgreesAt g M K Fin.elim0 x := by
  unfold Globals.AgreesAt; rw [show params K.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0]
  exact ⟨fun h Δ η => (cast_heq _ _).symm.trans (heq_of_eq (h Δ η)),
    fun h Δ η => eq_of_heq ((cast_heq _ _).trans (h Δ η))⟩

variable {ss k xs} {d : Standard.Linked .hol ss} (T : ClaimTable d.development.world F)
    {q : Shallow.NamedClaim d.development k} (c : T.Observation q xs)
    (N : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ d.development.world.types B N.families)

/-- A schedule on the denotations of the chosen native terms. Only
the initial instances require agreement. Other instances need their
equations in this kernel model, including beneath binders. -/
theorem ClaimTable.hol4_ordered_iff {base}
    (rows : ∀ Δ η, List (Equation ((Instances.hol4 g (N.restrict S) h Δ η).agrees T.model)))
    (check : ∀ Δ η, Equation.check T.compare base (rows Δ η) (Lem.ToHOL.refs c.checked.term))
    (initial : ∀ x ∈ base, Globals.AgreesAt g T.model (N.restrict S) Fin.elim0 x)
    (laws : ∀ Δ η row, row ∈ rows Δ η → row.holds) :
    (HOL4.kernelRoom O).Sat (.mk N)
      (translateWith (Δ := []) g c.checked.term (fun i => i.elim0)).lower ↔ q.Holds :=
  T.hol4_iff c g N h ((Mapping.onUses_iff _ _).mpr fun x hx =>
    (Instances.hol4_iff g _ h _ x).mp fun Δ η => Equation.discharge (check Δ η)
      (fun y hy => (Instances.hol4_iff g _ h _ y).mpr (initial y hy) Δ η) (laws Δ η) x hx)

end HOL4

universe u

/-- Construct the occurrence representation without assigning unused slots
or interpreting a polymorphic constant at every substitution. -/
def Instances.representation {l : Lem.ToHOL.Layout 0} (b : Lem.ToHOL.Binding F l)
    {N : HOLLight.Model.{u} l.sig} (A : Lem.ToHOL.AtomEquiv D l Fin.elim0 N)
    (read : Instances D F) (M : @Model D F)
    (slots : ∀ ρ {j} {r : Ref F 0} (hr : b.refs[j]? = some r),
      HOLLight.ConstEval N ρ (.user j []) (Lem.ToHOL.ty l.types r.type)
        (A.encode ρ r.type (b.covers (List.mem_of_getElem? hr)) (read r)))
    (same : ∀ r ∈ b.refs, read.agrees M r) :
    Lem.ToHOL.Representation b M Fin.elim0 N :=
  .ofAtoms b M A (fun ρ _ r hr => (same r (List.mem_of_getElem? hr)) ▸ slots ρ hr)

/-- Transfer the interpretation of the actual slots to the specification
using only constructor and definition rows for the decoded term. -/
theorem ClaimTable.isabelle_ordered_iff {ss k xs} {d : Standard.Linked .isabelle ss}
    (T : ClaimTable d.development.world F) {q : Shallow.NamedClaim d.development k}
    (c : T.Observation q xs) {K : @Model d.development.world.types F}
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame c.checked.term).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame c.checked.term).binding K Fin.elim0 N.obj.as.object)
    {base} {rows : List (Equation ((Instances.ofModel K).agrees T.model))}
    (check : Equation.check T.compare base rows (Lem.ToHOL.refs c.checked.term))
    (initial : ∀ x ∈ base, AgreesAt K T.model x) (laws : ∀ row ∈ rows, row.holds) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits c.checked.term).sentence ↔ q.Holds :=
  c.checked.isabelle_claim (Development.adaptedModel d.development).property
    (fun x _ => T.law x) N (transferSlots R (Equation.discharge check initial laws))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
