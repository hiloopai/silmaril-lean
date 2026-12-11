module

public import Consumers
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Maybe
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Transfer
meta import Lean.Util.CollectAxioms

/-! # One Isabelle/HOL signature per batch of native equations and consumers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open NativeFields Core Lem.ToHOL
attribute [local irreducible] Shallow.MaybeClaims.Whole.linked
noncomputable section

universe u
variable {xs : Fields}

abbrev bools := Boolean.reader client
abbrev boolTypes := bools.names.batchDomains [] booleans

theorem bool_sat (hit : xs ∈ booleans)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (bools.names.layout boolTypes).sign).Mod)
    (logic : Representation (bools.names.binding boolTypes) bools.model Fin.elim0 N.obj.as.object) :
    let c := (boolClaim hit).2
    Isabelle.Pure.Valid N.obj.as (bools.names.sentence boolTypes c.checked.term (c.domains hit)
      ((Subject.claim _).uses c.checked.decoded)) :=
  (bools.names.sentence_iff _ _ N logic _ _ _).mpr ((bools.value _ (boolClaim hit).2).trans (holds _))

abbrev orders := Order.reader client orderInputs
abbrev orderTypes := orders.names.batchDomains Order.nativeRows ordering

theorem order_sat (hit : xs ∈ ordering)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (orders.names.layout orderTypes).sign).Mod)
    (E : AtomEquiv world.types (orders.names.layout orderTypes) Fin.elim0 N.obj.as.object)
    (base : ∀ r ∈ Order.base, (Instances.ofSlots (orders.names.binding orderTypes) E).agrees orders.model r)
    (laws : ∀ p ∈ orders.names.premises orderTypes (Order.nativeSpec orderInputs.view) (List.subset_append_left ..),
      Isabelle.Pure.Valid N.obj.as p) :
    let c := (orderClaim hit).2
    Isabelle.Pure.Valid N.obj.as (orders.names.sentence orderTypes c.checked.term (c.domains hit)
      ((Subject.claim _).uses c.checked.decoded)) :=
  (orders.isabelle_branches_iff _ (orderClaim hit).2 N E (Order.nativeSpec orderInputs.view)
    (List.subset_append_left ..) _ base laws).mpr (holds _)

abbrev opts := Options.reader client optionInputs
abbrev optionTypes := opts.names.batchDomains Options.nativeRows options

theorem option_sat (hit : xs ∈ options)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (opts.names.layout optionTypes).sign).Mod)
    (E : AtomEquiv world.types (opts.names.layout optionTypes) Fin.elim0 N.obj.as.object)
    (base : ∀ r ∈ Options.initial, (Instances.ofSlots (opts.names.binding optionTypes) E).agrees opts.model r)
    (laws : ∀ p ∈ opts.names.premises optionTypes (Options.nativeSpec optionInputs.view) (List.subset_append_left ..),
      Isabelle.Pure.Valid N.obj.as p) :
    let c := (optionClaim hit).2
    Isabelle.Pure.Valid N.obj.as (opts.names.sentence optionTypes c.checked.term (c.domains hit)
      ((Subject.claim _).uses c.checked.decoded)) :=
  (opts.isabelle_branches_iff _ (optionClaim hit).2 N E (Options.nativeSpec optionInputs.view)
    (List.subset_append_left ..) _ base laws).mpr (holds _)

def sharedTypes := boolTypes ++ (orderTypes ++ optionTypes)
def shared := Joint.model orderInputs.view optionInputs.view
def native := Isabelle.HOL.model ((Joint.table.binding sharedTypes).model shared Fin.elim0)

theorem boolCovered : boolTypes ⊆ sharedTypes := List.subset_append_left ..
theorem orderCovered : orderTypes ⊆ sharedTypes := fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
theorem optionCovered : optionTypes ⊆ sharedTypes := fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

section
variable {F : Fragment} (T : ClaimTable world F) (p : T.names.Placement Joint.table)
  {bs rows} (cov : T.names.batchDomains bs rows ⊆ sharedTypes)

def claimIn {k} {q : Shallow.NamedClaim client.development k} (c : T.Observation q xs) (hit : xs ∈ rows) :=
  p.sentence sharedTypes c.checked.term (fun _ h => cov (c.domains hit h)) ((Subject.claim q).uses c.checked.decoded)

def equationIn {base} (s : Branch.Specifies T.names T.model base bs) (b : Branch F) (hb : b ∈ bs) :=
  p.equation sharedTypes b
    (fun _ h => cov (List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, hb, h⟩)))
    (fun _ h => s.covered (List.mem_flatMap.mpr ⟨b, hb, h⟩))

variable (ok : p.Agrees T.model shared)

include ok in
theorem claimIn_sat {k} {q : Shallow.NamedClaim client.development k} (c : T.Observation q xs) (hit : xs ∈ rows) :
    Isabelle.Pure.Valid native.obj.as (claimIn T p cov c hit) :=
  (p.sentence_iff ok sharedTypes native ((Joint.table.binding _).representation shared _) _ _ _).mpr
    ((T.value q c).trans (holds q))

include ok in
theorem equationIn_sat {base} (s : Branch.Specifies T.names T.model base bs) (b : Branch F) (hb : b ∈ bs) :
    Isabelle.Pure.Valid native.obj.as (equationIn T p cov s b hb) :=
  (p.equation_iff ok sharedTypes native ((Joint.table.binding _).representation shared _) b _ _).mpr
    (((s.iff T.model).mpr (fun _ _ => rfl)).2 b hb)
end

/-- The same standard expansion satisfies all 13 imported equations
and all 54 checked propositions, with one carrier map for its slots. -/
theorem joint :
    (∃ E : AtomEquiv world.types (Joint.table.layout sharedTypes) Fin.elim0 native.obj.as.object,
      ∀ r ∈ Joint.table.instances, (Instances.ofSlots (Joint.table.binding sharedTypes) E).agrees shared r) ∧
    (∀ b (h : b ∈ Order.nativeRows), Isabelle.Pure.Valid native.obj.as
      (equationIn orders Joint.orders orderCovered (Order.nativeSpec orderInputs.view) b h)) ∧
    (∀ b (h : b ∈ Options.nativeRows), Isabelle.Pure.Valid native.obj.as
      (equationIn opts Joint.options optionCovered (Options.nativeSpec optionInputs.view) b h)) ∧
    (∀ xs (h : xs ∈ booleans), Isabelle.Pure.Valid native.obj.as
      (claimIn bools Joint.bools boolCovered (boolClaim h).2 h)) ∧
    (∀ xs (h : xs ∈ ordering), Isabelle.Pure.Valid native.obj.as
      (claimIn orders Joint.orders orderCovered (orderClaim h).2 h)) ∧
    (∀ xs (h : xs ∈ options), Isabelle.Pure.Valid native.obj.as
      (claimIn opts Joint.options optionCovered (optionClaim h).2 h)) := by
  have l := Joint.order_ok orderInputs.view optionInputs.view
  have m := Joint.option_ok orderInputs.view optionInputs.view
  exact ⟨Joint.table.canonical_alignment sharedTypes shared,
    equationIn_sat orders Joint.orders orderCovered l _, equationIn_sat opts Joint.options optionCovered m _,
    fun _ h => claimIn_sat bools Joint.bools boolCovered (Joint.bool_ok _ _) (boolClaim h).2 h,
    fun _ h => claimIn_sat orders Joint.orders orderCovered l (orderClaim h).2 h,
    fun _ h => claimIn_sat opts Joint.options optionCovered m (optionClaim h).2 h⟩

/-- All the typed imports and native equations survive by literal
reduct. The claim comparison also holds in an admitted source extension. -/
theorem jointRooms {S : Institution.Metatheory.HolSig} (h : (Joint.table.layout sharedTypes).sign ≤ S) :
    ∃ Z : (Isabelle.HOL.inst.{0}.I.obj S).Mod,
      (Isabelle.HOL.inst.I.map (CategoryTheory.homOfLE h)).mod.obj Z = native ∧
      (∀ b (hb : b ∈ Order.nativeRows), (Isabelle.HOL.inst.I.obj S).Sat Z
        ((equationIn orders Joint.orders orderCovered (Order.nativeSpec orderInputs.view) b hb).map h)) ∧
      (∀ b (hb : b ∈ Options.nativeRows), (Isabelle.HOL.inst.I.obj S).Sat Z
        ((equationIn opts Joint.options optionCovered (Options.nativeSpec optionInputs.view) b hb).map h)) ∧
      ∀ (A : Development.Signature) (f : Development.Embedding (Development.adapted client.development) A) (L : A.Model),
        (∀ xs (hit : xs ∈ booleans), (Isabelle.HOL.inst.I.obj S).Sat Z
          ((claimIn bools Joint.bools boolCovered (boolClaim hit).2 hit).map h) ↔
            ((Development.assertion (boolClaim hit).1.claim).map f.hom).holds L.val) ∧
        (∀ xs (hit : xs ∈ ordering), (Isabelle.HOL.inst.I.obj S).Sat Z
          ((claimIn orders Joint.orders orderCovered (orderClaim hit).2 hit).map h) ↔
            ((Development.assertion (orderClaim hit).1.claim).map f.hom).holds L.val) ∧
        (∀ xs (hit : xs ∈ options), (Isabelle.HOL.inst.I.obj S).Sat Z
          ((claimIn opts Joint.options optionCovered (optionClaim hit).2 hit).map h) ↔
            ((Development.assertion (optionClaim hit).1.claim).map f.hom).holds L.val) := by
  let Z := Isabelle.HOL.model (Institution.Metatheory.HOL.Model.expand h native.obj.as.object)
  let c := Isabelle.HOL.inst.{0}.I.map (CategoryTheory.homOfLE h)
  have eq : c.mod.obj Z = native := Joint.reduct_expand h _
  have valid (p : Isabelle.Pure.Sentence _) := (c.sat Z p).trans
    (iff_of_eq (congrArg (fun X => (Isabelle.HOL.inst.I.obj _).Sat X p) eq))
  let R : Representation (Joint.table.binding sharedTypes) shared Fin.elim0 (c.mod.obj Z).obj.as.object :=
    eq.symm ▸ (Joint.table.binding _).representation shared Fin.elim0
  refine ⟨Z, eq, fun _ hb => (valid _).mpr (joint.2.1 _ hb), fun _ hb => (valid _).mpr (joint.2.2.1 _ hb),
    fun _ f L => ⟨?_, ?_, ?_⟩⟩
  · exact fun _ hit => ClaimTable.isabelle_joint_iff _ h Z _ (boolClaim hit).2 Joint.bools R (Joint.bool_ok _ _) _ f L
  · exact fun _ hit => ClaimTable.isabelle_joint_iff _ h Z _ (orderClaim hit).2 Joint.orders R (Joint.order_ok _ _) _ f L
  · exact fun _ hit => ClaimTable.isabelle_joint_iff _ h Z _ (optionClaim hit).2 Joint.options R (Joint.option_ok _ _) _ f L

run_elab do
  for thm in [``bool_sat, ``order_sat, ``option_sat, ``joint, ``jointRooms] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
