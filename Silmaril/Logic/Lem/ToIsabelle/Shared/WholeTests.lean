module

import Silmaril.Logic.Lem.ToIsabelle.Shared.Whole
import all Silmaril.Logic.Lem.Shallow.Whole
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Lean.Util.CollectAxioms

/-! # A checked packet library and its claims in the shared HOL and Isabelle/HOL rooms -/

namespace Silmaril.Logic.Lem.ToIsabelle.Shared.WholeTests
open Core Elaboration Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 30000

private def files := lem_files% [
  "client.lem" => "import Wire
theorem routed : forall p x.
  if p (Wire.Msg x) then p (Wire.choose (p (Wire.Msg x)) (Wire.Msg x) Wire.Stop) else true
assert yes : Wire.choose true true false
assert no : Wire.choose false true false",
  "wire.lem" => "type packet 'a = Msg of 'a | Stop
val choose : forall 'a. bool -> 'a -> 'a -> 'a
let choose b x y = if b then x else y"]

private def d := lem_standard% files .isabelle
private abbrev b := d.development
private theorem linked : Standard.linkSources .isabelle _ = .ok d := files.standard_ok _
private def routed := lem_goal% b ["Client", "routed"]
private def yes := lem_goal% b ["Client", "yes"]
private def no := lem_goal% b ["Client", "no"]
private theorem covered : (readLinked? d 64).isSome := by lem_rfl
private theorem polymorphic : routed.claim.body.params.length = 1 := by lem_rfl
private theorem yes_holds : yes.Holds := by intro δ ρ; lem_rfl
private theorem no_fails : ¬no.Holds := by
  lem_show ¬∀ (δ : TyEnv 0) (_ : @Env 0 0 b.world.types δ Fin.elim0), false = true
  exact fun h => Bool.false_ne_true (h Fin.elim0 (fun i => i.elim0))

attribute [local irreducible] d

private def sig : Elaboration.Signature := ⟨["a"], .arr .bool (.arr (.param 0) (.arr (.param 0) (.param 0)))⟩
private def choose := lem_public% d ["Wire", "choose"] sig
private noncomputable def run (δ : TyEnv 1) : Bool → (δ 0).carrier → (δ 0).carrier → (δ 0).carrier :=
  lem_native% choose.value δ
private theorem equation (δ : TyEnv 1) (z : Bool) (x y : (δ 0).carrier) :
    run δ z x y = if z then x else y := by lem_rfl

private def packet : Ty 1 := .named ⟨["Wire"], "packet", 1, 0⟩ Fin.elim0 Ty.param
private abbrev Packet (δ : TyEnv 1) := @Val _ d.prepared.types (fun _ => δ 0) packet
private def msg := lem_export% b ["Wire", "Msg"] ⟨1, .arr (.param 0) packet⟩
private noncomputable def send (δ : TyEnv 1) : (δ 0).carrier → Packet δ := msg.apply (fun _ => δ 0)

private def stop := lem_export% b ["Wire", "Stop"] ⟨1, packet⟩
private noncomputable def halt (δ : TyEnv 1) : Packet δ := stop.apply (fun _ => δ 0)
private abbrev packets (δ : TyEnv 1) : TyEnv 1 := fun _ => @Ty.denote _ d.prepared.types (fun _ => δ 0) packet

private theorem pass (δ : TyEnv 1) (p : Packet δ → Bool) (x : (δ 0).carrier) :
    (if p (send δ x) then p (run (packets δ) (p (send δ x)) (send δ x) (halt δ)) else true) = true := by
  rw [equation]
  cases h : p (send δ x) <;> simp [h]

private theorem routed_holds : routed.Holds := by lem_apply_curried pass

open Reconstruction.Expression.Read.Combined
open Standard.Denotation.Whole (pinned_datatype withInputLaw datatypeMeaning matched Justified)
open Development (pinned)

-- Accept only datatype installations with a pinned primitive batch. Add the
-- variation law to the very plan and operands accepted by the reader.
private def installs {t} (p : Standard.Prepared t) :
    InstallReaderAt ((withInputLaw (Guarded.alignment p (Datatypes.law p.groups))
      (datatypeMeaning p.groups) pinned).install) (some p.rules) p.types :=
  fun hr hd i =>
    if h : Development.installs i.extension then
      ((Datatype.Source.Whole.reader p).atTypes p.types |>.install hr hd i).map fun ⟨ok⟩ =>
        ⟨ok.elim fun x law => ⟨x, law, pinned_datatype x law h⟩⟩
    else none

private def bundle := Bundle.ofInstall (installs d.prepared)
private def u := lem_certificate% d using (bundle.reader d.prepared 64)
private theorem justified :
    Justified (Guarded.alignment d.prepared (Datatypes.law d.prepared.groups))
      (datatypeMeaning d.prepared.groups) b pinned :=
  matched u.tree u.matches
private noncomputable def m := Shallow.Matched.ofCertificate d u
private theorem order : ChainTree.erase _ u.tree.files = files.val.reverse :=
  (ChainTree.erase_eq _ u.tree.files).trans (by lem_rfl)
private theorem source : m.SourceHolds routed ∧ m.SourceHolds yes ∧ ¬m.SourceHolds no :=
  ⟨(m.source_iff routed).mpr routed_holds, (m.source_iff yes).mpr yes_holds, mt (m.source_iff no).mp no_fails⟩

open Lem.ToHOL.Shared.Whole (Reading job)
open Standard.VerifiedTargets (Imports includeImports restore)
open Development (fixed runtime adaptedModel)
open Development.Target (permitted permitted_iff)

private noncomputable def readGoal {k} (q : Shallow.NamedObligation b k) : Reading u :=
  ⟨m.goal q, List.mem_of_find?_eq_some (Option.some_get _).symm⟩

private abbrev Inputs := Interpretation (Imports b.files.extension)
private abbrev ok (I : Inputs) := permitted pinned b.files.extension (fixed _) I
private def table : Inputs := (runtime b.world).reduct (includeImports b.files.extension)
private theorem allowed : ok table :=
  ((Development.Target.hol.admitted_iff pinned b.files.extension (fixed _) (runtime b.world)).mp
    (adaptedModel b).property).2

private theorem pinned_eq (I : Inputs) (h : ok I) : restore b.files.extension I = runtime b.world :=
  Set.mem_singleton_iff.mp ((Set.ext_iff.mp (Development.adapted_models b) _).mp
    ((permitted_iff _ _ _ I).mp h))

noncomputable section

-- Pinning recovers the designated meaning at the earlier claim site.
private def lexical (x : Reading u) (M : Interpretation x.val.claim.origin.frag)
    (eq : M = runtime x.val.claim.origin) :
    { μ : x.val.Meaning M.types // x.val.Realized M μ ∧
      (x.val.Holds M μ ↔ x.val.Holds (runtime x.val.claim.origin) (Guarded.goalMeaning x.val)) } := by
  subst M
  exact ⟨_, Guarded.goalRealized _ (by rw [b.files.extension.rules_eq]; rfl), Iff.rfl⟩

private def realize (I : Inputs) (h : ok I) (x : Reading u) :=
  lexical x ((restore b.files.extension I).reduct x.val.claim.extension.hom)
    ((congrArg _ (pinned_eq I h)).trans (Development.runtime_reduct _))

open Classical
private def xs := Lem.ToHOL.Shared.entries b
private theorem inc : Lem.ToHOL.Shared.entries b ⊆ xs := fun _ h => h
private abbrev loc (x : Reading u) := Lem.ToHOL.Shared.Schema.goal inc (job u x)

private theorem definition_site : ∃ decl, (decl, Job.definition choose.value.key choose.ns choose.spec choose.rhs) ∈
    ChainTree.schedule _ m.tree.files := m.public_site choose

private theorem original (I : Inputs) (h : ok I) (δ : TyEnv 1) :
    HEq ((restore b.files.extension I).terms _ choose.value.symbol δ)
      (denote choose δ) := by
  let pick (M : Interpretation b.world.frag) : Bool → (δ 0).carrier → (δ 0).carrier → (δ 0).carrier :=
    M.terms sig.scheme choose.value.symbol δ
  have e : pick (runtime b.world) = choose.value.apply δ := by lem_rfl
  exact heq_of_eq ((congrArg pick (pinned_eq I h)).trans (e.trans (denotes choose δ)))

private theorem site_count : (CrossTarget.Scheduled.sites b.files).length = 1 := by lem_rfl

private theorem installed (a : CrossTarget.Scheduled.Site b.world) (ha : a ∈ CrossTarget.Scheduled.sites b.files) :
    ∃ x : Installation (Datatypes.contract d.prepared.groups) a.install.extension a.scope a.decl a.pub,
      Datatypes.law d.prepared.groups x ∧ ∀ I, ok I →
        datatypeMeaning d.prepared.groups x ((restore b.files.extension I).reduct a.suffix.hom) := by
  exact (Lem.ToHOL.Shared.Whole.installation (b := b) (xs := xs) pinned (fixed _) justified a ha).imp
    fun _ e => ⟨e.1, fun I h => (e.2 I h).1⟩

open Lem.ToHOL.Shared.Schema (width binding row)
private theorem capacity : width xs = 1 := by lem_rfl
private def instanceRef : Ref b.world.frag (width xs) :=
  ⟨_, choose.value.symbol, fun _ => capacity.symm ▸ packet⟩
private abbrev route := Lem.ToHOL.Shared.Schema.goal inc (Lem.ToHOL.Shared.Goal.ofNamed b routed)
private theorem same_route : loc (readGoal routed) = route :=
  congrArg (Lem.ToHOL.Shared.Schema.goal inc) (Subtype.ext (m.goal_eq routed))

-- Check the resolved symbol and the substituted type arguments separately.
private def call := (row xs route).refs[2]'(by decide +kernel)
private def args : Fin 1 → Ty (width xs) := cast (by lem_rfl) call.args
private theorem at_packet : (row xs route).refs[2]? = some instanceRef := by
  have sym : (row xs route).refs[2]? = some ⟨sig.scheme, choose.value.symbol, args⟩ := by lem_rfl
  have inst : ∀ i, args i = capacity.symm ▸ packet := by decide +kernel
  exact sym.trans (congrArg (fun σ => some (Ref.mk sig.scheme choose.value.symbol σ)) (funext inst))

private theorem retained : instanceRef ∈ (binding xs).refs :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨route, List.mem_attach _ _, List.mem_of_getElem? at_packet⟩)

attribute [local irreducible] xs

-- Read an actual slot of the Isabelle projection through its HOL reduct.
private theorem packet_slot (I : Inputs) (h : ok I) (δ : TyEnv (width xs)) :
    let M := restore b.files.extension I
    letI := M.types
    let B := binding xs
    let A := (Schema.project (xs := xs) I δ).obj.as.object
    let θ : TyEnv 1 := fun _ => (capacity.symm ▸ packet : Ty (width xs)).denote δ
    ∃ R : Lem.ToHOL.Representation B M.terms δ A, ∃ v : Val δ instanceRef.type, HEq v (denote choose θ) ∧
      ∀ ρ, HOLLight.ConstEval A ρ (.user (B.refs.idxOf instanceRef) [])
        (Lem.ToHOL.ty (Lem.ToHOL.Shared.Schema.layout xs).types instanceRef.type)
        (R.encode ρ (B.covers retained) v) := by
  let M := restore b.files.extension I
  let _ := M.types
  let R := (binding xs).representation M.terms δ
  exact ⟨R, instanceRef.eval M.terms δ, (cast_heq _ _).trans (original I h _),
    fun ρ => R.slot ρ (List.getElem?_idxOf retained)⟩

private theorem transfer (I : Inputs) (h : ok I) {k} (q : Shallow.NamedObligation b k) :
    let i := loc (readGoal q)
    ((∀ δ, (Lem.ToHOL.Shared.Schema.sequent xs i).shallow (Lem.ToHOL.Shared.Schema.project I δ)) ↔
      m.SourceHolds q) ∧
    ((∀ δ, (Schema.room xs).Sat (Schema.project I δ) (Schema.judgment xs i)) ↔ m.SourceHolds q) :=
  let e := realize I h (readGoal q)
  ⟨(Lem.ToHOL.Shared.Whole.shallow_iff u inc I _ _ e.property.1).trans e.property.2,
    (Whole.project_iff u inc I _ _ e.property.1).trans e.property.2⟩

private abbrev sat (I : Inputs) (δ : TyEnv (Lem.ToHOL.Shared.Schema.width xs)) {k}
    (q : Shallow.NamedObligation b k) :=
  (Schema.room xs).Sat (Schema.project I δ) (Schema.judgment xs (loc (readGoal q)))

private theorem joint :
    ∃ I : Inputs, ok I ∧
      (∀ δ, Schema.project I δ ∈
        (Schema.room xs).modelsOf (Isabelle.HOL.translate '' Lem.ToHOL.Shared.Schema.equations inc)) ∧
      (∀ δ, sat I δ routed) ∧ (∀ δ, sat I δ yes) ∧ ∃ δ, ¬sat I δ no := by
  have e := Schema.models_iff inc table ∅
  erw [Set.image_empty, Set.union_empty] at e
  exact ⟨table, allowed, e.mpr (fun _ h => h.elim), (transfer table allowed routed).2.mpr source.1,
    (transfer table allowed yes).2.mpr source.2.1, not_forall.mp (mt (transfer table allowed no).2.mp source.2.2)⟩

private abbrev S := Development.adapted b
private abbrev hol (q : Lem.ToHOL.Shared.Goal b) :=
  Lem.ToHOL.Shared.Schema.assertion xs (Lem.ToHOL.Shared.Schema.goal inc q)
private abbrev isa (q : Lem.ToHOL.Shared.Goal b) := Schema.assertion xs (Lem.ToHOL.Shared.Schema.goal inc q)
private abbrev ps := job u '' {readGoal yes}

private abbrev holFollows {k} (q : Shallow.NamedObligation b k) :=
  (Development.hol.I.obj S).Entails (hol '' ps) (hol (job u (readGoal q)))

private abbrev isaFollows {k} (q : Shallow.NamedObligation b k) :=
  (Development.isabelle.I.obj S).Entails (isa '' ps) (isa (job u (readGoal q)))

-- The reverse implication from entailment uses the exhibited input and the true premise.
private theorem with_yes {k} (q : Shallow.NamedObligation b k) :
    (holFollows q ↔ m.SourceHolds q) ∧ (isaFollows q ↔ m.SourceHolds q) := by
  have e := Whole.rooms_iff u inc pinned (fixed _) (fun I h x => (realize I h x).val)
    {readGoal yes} (readGoal q) (fun I h x _ => (realize I h x).property.1)
  suffices eq : _ ↔ m.SourceHolds q from ⟨e.1.trans eq, e.2.trans eq⟩
  refine ⟨fun t => (realize table allowed _).property.2.mp (t table allowed ?_),
    fun t I h _ => (realize I h _).property.2.mpr t⟩
  rintro _ rfl
  exact (realize table allowed _).property.2.mpr source.2.1

private theorem rooms : holFollows routed ∧ isaFollows routed ∧ ¬holFollows no ∧ ¬isaFollows no :=
  ⟨(with_yes routed).1.mpr source.1, (with_yes routed).2.mpr source.1,
    mt (with_yes no).1.mp source.2.2, mt (with_yes no).2.mp source.2.2⟩

end

run_cmd do
  for n in [``linked, ``covered, ``order, ``definition_site, ``equation, ``site_count, ``installed,
      ``polymorphic, ``same_route, ``packet_slot, ``source, ``transfer, ``joint, ``rooms, ``Lem.ToHOL.Shared.Whole.covers,
      ``Lem.ToHOL.Shared.Whole.denote, ``Lem.ToHOL.Shared.Whole.installation, ``Lem.ToHOL.Shared.Whole.shallow_iff,
      ``Lem.ToHOL.Shared.Whole.inputs_iff, ``Whole.project_iff, ``Whole.rooms_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

end Silmaril.Logic.Lem.ToIsabelle.Shared.WholeTests
