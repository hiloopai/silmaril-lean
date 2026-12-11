module

public import Silmaril.Logic.Lem.Library.Collections.Installation.Unavailable
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Installation.Value

/-! # Collection input equations at the original job and in linked models -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Installation
open Core Elaboration Development CrossTarget.Scheduled
open Reconstruction.Whole (Bundle InstallReaderAt)
open Standard.Denotation.Whole (Meaning inputLaw site_admitted)
open Standard.VerifiedTargets (Imports restore restore_free)

variable {D : TypeModel} {t : Surface.Target} {r : Rules} {lib : Supply D}
    {inc : Component (rules lib t) r D} {cls : Component (Classes.Adapter.rules t) r D}
    {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

theorem here_along (inc : Component (rules lib t) r D) (f : Extension w v) (hr : w.rules = some r) (hd : w.types = D) :
    letI := D
    (here inc (f.rules_eq.trans hr) (f.types_eq.trans hd)).hom = (here inc hr hd).hom.comp f.hom :=
  Proofs.here_along inc f hr hd

/-- Designated runtime only. The existing `Realized.map` and
`Realized.shallow` transport and apply this equation. -/
theorem Binding.realized (a : Binding inc cls f s d p) :
    Realized a.op ((lib a.op).get a.supplied) v.frame := Proofs.realized a

variable (inc cls)

/-- Other models may change the supplied operation or even use their
dictionary arguments. Only the identity of the incoming symbol is fixed. -/
def meaning : Meaning (contract inc cls) :=
  fun {_ _ f s d p} _ N => ∀ a : Binding inc cls f s d p, Exports f a.op.slot.key a.slot N

def law : Reconstruction.Whole.Contract.Law (contract inc cls) :=
  fun {_ _ f _ _ _} x => ∀ I : Interpretation (Imports f), meaning inc cls x (restore f I)

theorem valid (x : Reconstruction.Whole.Installation (contract inc cls) f s d p) : law inc cls x :=
  fun I a => Proofs.admitted a _ _ (restore_free f I).1

def reader : InstallReaderAt (law inc cls) (some r) D :=
  fun {_ s d p} hr hd i => (check? inc cls hr hd i.extension s d p).map
    fun a => ⟨a.installation, valid inc cls _⟩

/-- Both callbacks inspect the original transition, even when another
policy has priority over the selected component. -/
def bundle : Bundle (some r) D :=
  ((Bundle.ofInstall (reader inc cls)).union (Bundle.ofInstall (typeOnlyReader lib cls))).restrict
    (· matches .spec ..)

def standard (plan : Standard.Prepared t) (i : Component plan.rules r plan.types) : Bundle (some r) plan.types :=
  bundle (standardPart plan i) (plan.classes.trans i)

/-- Additional HOL4 callback for the function-valued ARB. All other
inputs come from the original Standard component. -/
def ordered (plan : Standard.Prepared .hol) (arb : Ordered.Arbitrary)
    (i : Component (Ordered.policy plan arb) r plan.types) : Bundle (some r) plan.types :=
  let h : (rules (Ordered.supply plan arb) .hol).target = plan.rules.target := rfl
  let extra := (Component.left h).trans i
  let base := (Component.right h).trans i
  (Bundle.ofInstall (reader extra (plan.classes.trans base))).restrict fun
    | .spec x .. => x.val == Op.ordered.slot.name
    | _ => false

variable {inc cls} {reg : Registry} {fs : List Surface.File} {target : Surface.Target}
    (b : Build target reg w fs) {z : Site b.world}

/-- Identify this input in the initial component, through the exact history. -/
theorem Binding.input (a : Binding inc cls z.install.extension z.scope z.decl z.pub)
    (hr : w.rules = some r) (hd : w.types = D) :
    z.through.hom _ a.slot = b.files.extension.hom _ ((here inc hr hd).hom _ (.op a.op a.supplied)) := by
  have h := (here_along inc z.through a.on a.types).symm.trans (here_along inc b.files.extension hr hd)
  exact congrFun (congrFun h _) (.op a.op a.supplied)

/-- The other jobs need no Whole certificates. The occurrence ties the
incoming slot and its suffix to this very history. -/
theorem linked (occurs : z ∈ sites b.files) (a : Binding inc cls z.install.extension z.scope z.decl z.pub)
    (P : InstallPolicy) (C : Contract w.frag) {N : Interpretation b.world.frag}
    (h : N ∈ (follow P b.files.extension C).admitted) : Exports z.through a.op.slot.key a.slot N := by
  have ok : inputLaw P (meaning inc cls) a.installation := fun I _ => valid inc cls _ I
  exact (site_admitted z occurs a.installation ok C ⟨N, h⟩ a).along z.suffix

universe u v

/-- The same input equation in the source reduct of any target model
satisfying the compiled defining equations. -/
theorem target_exports {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {g : Silmaril.Inst.Comorphism Core.institution B} (E : Target.EquationCompiler g)
    (occurs : z ∈ sites b.files) (a : Binding inc cls z.install.extension z.scope z.decl z.pub)
    (X : B.Mod (g.sig b.world.frag)) (eqs : E.Solves b.files.extension X) :
    Exports z.through a.op.slot.key a.slot (g.mod _ X) := by
  rw [← (E.solves_iff _ X).mp eqs]
  exact linked b occurs a _ _ (restore_free _ _).1

variable {N : Interpretation v.frag} {o : Op} {slot : w.frag.Const o.profile.lower}
    {c : v.frag.Const o.profile.lower}

theorem Exports.value (e : Exports f o.slot.key slot N) (hit : v.lookup o.slot.key = some ⟨_, c⟩) :
    N.terms _ c = (N.reduct f.hom).terms _ slot := by
  obtain ⟨a, ha, val⟩ := e
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hit.symm.trans ha))).2
  exact val

/-- Necessary and sufficient agreement at a single slot. Neither the
other imports nor the type model need coincide with the designated runtime. -/
theorem Exports.reference_iff (e : Exports f o.slot.key slot N) (hit : v.lookup o.slot.key = some ⟨_, c⟩)
    (ref : o.Value N.types) :
    N.terms _ c = lift o ref ↔ (N.reduct f.hom).terms _ slot = lift o ref := by
  rw [e.value hit]; rfl

theorem Exports.apply (e : Exports f o.slot.key slot N) (hit : v.lookup o.slot.key = some ⟨_, c⟩)
    (ref : o.Value N.types) (agrees : (N.reduct f.hom).terms _ slot = lift o ref)
    (δ : TyEnv o.profile.plain.arity) (ds : @Env _ _ N.types δ (o.profile.domains Ty.param)) :
    letI := N.types
    Curried.uncurry δ _ _ (N.terms _ c δ) ds = ref δ := by
  rw [(e.reference_iff hit ref).mpr agrees]
  exact lift_apply o ref δ ds

end Silmaril.Logic.Lem.Library.Collections.Installation
