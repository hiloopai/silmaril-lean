module

import Silmaril.Logic.HOL4.FromLem.Shared.Whole
import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
import all Silmaril.Logic.Lem.ToIsabelle.Shared.WholeTests
import all Silmaril.Logic.Lem.Shallow.Whole
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Lean.Util.CollectAxioms

/-! The shared original files, independently linked and read for HOL4. -/

namespace Silmaril.Logic.HOL4.FromLem.Shared.WholeTests
open Lem
open Lem.ToHOL.Shared (goalSite entries)
open Lem.ToHOL.Shared.Whole (Reading job)
open Lem.Reconstruction.Expression.Read.Combined.Guarded (alignment goalMeaning goalRealized)
open Lem.Standard.Denotation.Whole (datatypeMeaning Justified matched)
open Development (runtime adaptedModel pinned fixed)
open scoped Shallow
set_option maxRecDepth 30000

private def files := Lem.ToIsabelle.Shared.WholeTests.files
private def texts {ss} (_ : Shallow.Parsed ss) := ss
public def sources : List (String × String) := texts files
private def d := lem_standard% files .hol
private abbrev b := d.development
private theorem linked : Lem.Standard.linkSources .hol sources = .ok d := files.standard_ok _
private def routed := lem_goal% b ["Client", "routed"]
private def yes := lem_goal% b ["Client", "yes"]
private def no := lem_goal% b ["Client", "no"]
private theorem yes_holds : yes.Holds := by intro δ ρ; lem_rfl
private theorem no_fails : ¬no.Holds := by
  lem_show ¬∀ (δ : Core.TyEnv 0) (_ : @Core.Env 0 0 b.world.types δ Fin.elim0), false = true
  exact fun h => Bool.false_ne_true (h Fin.elim0 (fun i => i.elim0))

attribute [local irreducible] d
private def choose := lem_public% d ["Wire", "choose"] Lem.ToIsabelle.Shared.WholeTests.sig
private def packet := Lem.ToIsabelle.Shared.WholeTests.packet
private def msg := lem_export% b ["Wire", "Msg"] ⟨1, .arr (.param 0) packet⟩
private def stop := lem_export% b ["Wire", "Stop"] ⟨1, packet⟩
private abbrev Packet (δ : Core.TyEnv 1) := @Core.Val _ d.prepared.types (fun _ => δ 0) packet
private noncomputable def send (δ : Core.TyEnv 1) : (δ 0).carrier → Packet δ := msg.apply (fun _ => δ 0)
private noncomputable def halt (δ : Core.TyEnv 1) : Packet δ := stop.apply (fun _ => δ 0)

private theorem body (δ : Core.TyEnv 1) :
    Reconstruction.Expression.Read.Combined.denote choose δ =
      (fun (z : Bool) (x y : (δ 0).carrier) => if z then x else y) := by
  have h : choose.value.apply δ = (fun (z : Bool) (x y : (δ 0).carrier) => if z then x else y) := by lem_rfl
  exact (Reconstruction.Expression.Read.Combined.denotes choose δ).symm.trans h

private theorem pass (δ : Core.TyEnv 1) (p : Packet δ → Bool) (x : (δ 0).carrier) :
    (if p (send δ x) then p (if p (send δ x) then send δ x else halt δ) else true) = true := by
  cases h : p (send δ x) <;> simp [h]

private theorem routed_holds : routed.Holds := by lem_apply_curried pass
private def bundle := Reconstruction.Whole.Bundle.ofInstall (Lem.ToIsabelle.Shared.WholeTests.installs d.prepared)
private def u := lem_certificate% d using (bundle.reader d.prepared 64)
private theorem justified :
    Justified (alignment d.prepared (Reconstruction.Whole.Datatypes.law d.prepared.groups))
      (datatypeMeaning d.prepared.groups) b pinned := matched u.tree u.matches

private noncomputable def m := Shallow.Matched.ofCertificate d u
private noncomputable def read {k} (q : Shallow.NamedObligation b k) : Reading u :=
  ⟨m.goal q, List.mem_of_find?_eq_some (Option.some_get _).symm⟩

private theorem source : m.SourceHolds routed ∧ m.SourceHolds yes ∧ ¬m.SourceHolds no :=
  ⟨(m.source_iff routed).mpr routed_holds, (m.source_iff yes).mpr yes_holds, mt (m.source_iff no).mp no_fails⟩

private theorem seen : recognized b := by lem_rfl
noncomputable local instance : DecidableEq (Seen b) := equality seen

open Lem.ToHOL.Shared (Goal)

private theorem schedule : Reconstruction.Whole.ChainTree.erase _ u.tree.files = files.val.reverse :=
  (Reconstruction.Whole.ChainTree.erase_eq _ u.tree.files).trans (by lem_rfl)

private theorem definition_site : ∃ decl, (decl, Elaboration.Job.definition choose.value.key choose.ns choose.spec choose.rhs) ∈
    Reconstruction.Whole.ChainTree.schedule _ u.tree.files := m.public_site choose

private theorem rows :
    (ToHOL.Shared.collect b).equations.map Prod.fst = [["Wire", "choose"]] ∧
      b.obligations = [routed.claim, yes.claim, no.claim] ∧ (CrossTarget.Scheduled.sites b.files).length = 1 :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private abbrev row {k} (q : Shallow.NamedObligation b k) := goalSite b (Goal.ofNamed b q)
private theorem same {k} (q : Shallow.NamedObligation b k) : goalSite b (job u (read q)) = row q :=
  congrArg (goalSite b) (Subtype.ext (m.goal_eq q))

private def call {n} (a : Core.Ty n) : Core.Ref b.world.frag n :=
  ⟨_, choose.value.symbol, fun _ => a⟩
private theorem poly : (row routed).val.1 = 1 := by lem_rfl
private def found := (row routed).val.2.refs[2]'(by decide +kernel)
private def args : Fin 1 → Core.Ty (row routed).val.1 := cast (by lem_rfl) found.args
private theorem at_packet : (row routed).val.2.refs[2]? = some (call (poly.symm ▸ packet)) := by
  have sym : (row routed).val.2.refs[2]? = some ⟨_, choose.value.symbol, args⟩ := by lem_rfl
  have inst : ∀ j, args j = poly.symm ▸ packet := by decide +kernel
  exact sym.trans (congrArg (fun τ => some (Core.Ref.mk _ choose.value.symbol τ)) (funext inst))
private theorem at_bool : (row yes).val.2.refs[0]? = some (call .bool) := by lem_rfl
private theorem at_no : (row no).val.2.refs[0]? = some (call .bool) := by lem_rfl

noncomputable section
private def W := Family.generated (ToHOL.Shared.Schema.width (entries b))
private abbrev S := signature b W.lib
private abbrev L := allocate b W.lib

open Lem.Standard.VerifiedTargets (Imports restore)
open Lem.Development.Target (permitted permitted_iff)
private abbrev X := adaptedModel b
private abbrev ok (I : Core.Interpretation (Imports b.files.extension)) := permitted pinned b.files.extension (fixed _) I

private def key : Seen b := ⟨_, covers (row yes) _ (List.mem_of_getElem? at_bool)⟩

-- All three occurrences read the same port in *any* fitting model.
private def agrees (N : Model S) {n} (a : Core.Ty n) :=
  ∀ σ : Fin n → Ty W.ops 0,
    let τ := fun (_ : Fin 1) => (ty W.lib a).subst σ
    HEq ((L key).read N τ)
      (Reconstruction.Expression.Read.Combined.denote choose
        (fun _ => @Core.Ty.denote _ d.prepared.types (params N.families σ) a))

private theorem calls (N : Model S) (fit : Fits L X.val N) :
    agrees N (poly.symm ▸ packet) ∧ agrees N (.bool : Core.Ty (row yes).val.1) ∧
      agrees N (.bool : Core.Ty (row no).val.1) := by
  have e (i : ToHOL.Shared.Site b) (a : Core.Ty i.val.1) (h : call a ∈ i.val.2.refs) : agrees N a :=
    Whole.definition L choose N fit i (fun _ => a) h
  exact ⟨e _ _ (List.mem_of_getElem? at_packet), e _ _ (List.mem_of_getElem? at_bool), e _ _ (List.mem_of_getElem? at_no)⟩

private theorem installed (j : CrossTarget.Scheduled.Site b.world) (hj : j ∈ CrossTarget.Scheduled.sites b.files) :
    ∃ x : Reconstruction.Whole.Installation (Reconstruction.Whole.Datatypes.contract d.prepared.groups)
      j.install.extension j.scope j.decl j.pub,
      Reconstruction.Whole.Datatypes.law d.prepared.groups x ∧ datatypeMeaning d.prepared.groups x (X.val.reduct j.suffix.hom) :=
  (Whole.installation L pinned (fixed _) justified j hj).imp fun _ h => ⟨h.1, (h.2 X).1⟩

-- Interpret the lexical forms in the world where the job was issued.
private def lexical (x : Reading u) (M : Core.Interpretation x.val.claim.origin.frag)
    (eq : M = runtime x.val.claim.origin) :
    { μ : x.val.Meaning M.types // x.val.Realized M μ ∧
      (x.val.Holds M μ ↔ x.val.Holds (runtime x.val.claim.origin) (goalMeaning x.val)) } := by
  subst M
  exact ⟨_, goalRealized _ (by rw [b.files.extension.rules_eq]; rfl), Iff.rfl⟩

private def real (x : Reading u) :=
  lexical x (X.val.reduct x.val.claim.extension.hom) (Development.runtime_reduct _)

private theorem pinned_eq (I) (h : ok I) : restore b.files.extension I = runtime b.world :=
  Set.mem_singleton_iff.mp ((Set.ext_iff.mp (Development.adapted_models b) _).mp
    ((permitted_iff _ _ _ I).mp h))

private def realize (I) (h : ok I) (x : Reading u) :=
  lexical x ((restore b.files.extension I).reduct x.val.claim.extension.hom)
    ((congrArg _ (pinned_eq I h)).trans (Development.runtime_reduct _))

private abbrev ps : Set (Reading u) := {read yes}
private abbrev stmt {k} (q : Shallow.NamedObligation b k) := conclusion L W.parameters (job u (read q))
private abbrev assumptions := (presentation L).axioms ∪ instances L (goalSite b '' (job u '' ps))
private abbrev follows {k} (q : Shallow.NamedObligation b k) :=
  (jointRoom pinned (fixed _) L W.parameters).Entails (conclusion L W.parameters '' (job u '' ps)) (stmt q)

private theorem rooms : follows routed ∧ ¬follows no := by
  have e {k} (q : Shallow.NamedObligation b k) :=
    Whole.rooms_iff u L pinned (fixed _) W.parameters W.separated (allocate_inj b W.lib)
      (fun I h x => (realize I h x).val) ps (read q) (fun I h x _ => (realize I h x).property.1)
  refine ⟨(e routed).mpr (fun I h _ => (realize I h _).property.2.mpr source.1), ?_⟩
  obtain ⟨I, h⟩ := (ToHOL.Shared.nonempty_iff b pinned (fixed _)).mp ⟨X⟩
  intro bad
  apply source.2.2
  apply (realize I h (read no)).property.2.mp
  apply (e no).mp bad I h
  rintro _ rfl
  exact (realize I h _).property.2.mpr source.2.1

attribute [local irreducible] W

-- One witness satisfies every equation, every 'yes' instance and every
-- 'routed' instance, but refutes the designated instance of 'no'.
private theorem joint :
    ∃ N, Fits L X.val N ∧ .mk N ∈ (room S).modelsOf assumptions ∧
      (∀ σ, (room S).Sat (.mk N) (sentence L (goalSite b (job u (read routed))) σ)) ∧
      ¬(room S).Sat (.mk N) (stmt no) := by
  have ex := Whole.countermodel u L W.parameters W.separated (allocate_inj b W.lib) X
    ps (read no) (fun x => (real x).val) (fun x _ => (real x).property.1)
    (by rintro _ rfl; exact (real _).property.2.mpr source.2.1) (mt (real _).property.2.mp source.2.2)
  exact ex.imp fun N h => ⟨h.1, h.2.1, original_instance u.tree u.matches (read routed) X N h.1 _
    (real _).property.1 ((real _).property.2.mpr source.1), h.2.2⟩

private theorem rejected : stmt no ∉ assumptions ∧ ∀ H : List (Sentence S), (∀ p ∈ H, p ∈ assumptions) →
    IsEmpty (HOL.Proves HOL.emptyBound (H.map fun p => p.lower.tm) (stmt no).lower.tm) := by
  have sat := joint.choose_spec.2.1
  have fail := joint.choose_spec.2.2.2
  exact ⟨fun h => fail (sat _ h),
    fun H ok => ⟨fun p => fail (proves_sound p (.mk joint.choose) (fun q h => sat q (ok q h)))⟩⟩
end

run_cmd do
  for n in [``linked, ``schedule, ``rows, ``justified, ``source, ``definition_site, ``body, ``same, ``calls, ``installed,
      ``rooms, ``joint, ``rejected, ``Whole.goals, ``Whole.project_iff, ``Whole.simultaneous, ``Whole.countermodel,
      ``Whole.rooms_iff, ``Whole.of_proves, ``Whole.installation, ``Whole.uses, ``Whole.denote, ``Whole.definition] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

end Silmaril.Logic.HOL4.FromLem.Shared.WholeTests
