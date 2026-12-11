module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link
public import Silmaril.Logic.Lem.Datatype.Patterns.Read
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Calls
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Link

/-! # Original definitions and claims in the designated W-type model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Prepared
open Elaboration Reconstruction.Whole
variable {U : Profiles} {C : Description U} [Labels.Carriers C] [Labels.View C] {n : Nat} {P : Prepared C n} {t : Surface.Target}

/-- Recover all tagged constructors at their actual qualified names
after any later definitions or installations. -/
theorem declaredIn {path inputs ds} (b : DevelopmentWith (P.policy t) P.types inputs)
    (src : InSources inputs path (.types ds)) :
    ∃ s l p w, s.path = path ∧ p.valid s ∧ P.Declaration w s ⟨l, .types ds⟩ p b.world.frame :=
  Proofs.declaredIn b src

variable (P t)

def contract : Contract :=
  fun {w v} _ s d p _ => P.Declaration w.frame s d p v.frame

def law : Contract.Law P.contract :=
  fun {w v _ s d p} _ => ∀ {u}, Extension v u → P.Declaration w.frame s d p u.frame

def reading : PatternReader (P.policy t) P.types where
  profile := P.profile
  part := Component.right (a := P.rules t) (b := Pattern.Linker.rulesWith P.profile t P.types) rfl
  evidence := P.supply t (Component.left (a := P.rules t) (b := Pattern.Linker.rulesWith P.profile t P.types) rfl)

open Reconstruction.Expression
open Numeric.Source.Meaning (Instances)

abbrev forms (w : World) (ns : Namespace) (ps : List String) : Forms ps :=
  Forms.sum (Instances (Instances.present w.frame) ns ps) ((P.reading t).Form w ns ps)

def ready (w : World) (ns : Namespace) (ps : List String) : Condition (P.forms t w ns ps) w.frag :=
  Condition.sum (Instances.ready w ns) ((P.reading t).ready w ns ps)

def code (w : World) (ns : Namespace) (ps : List String) : Handler (P.forms t w ns ps) (Site.Code w.frag) :=
  Handler.sum Instances.code ((P.reading t).code w ns ps)

def source : Reconstruction.Whole.Profile := ⟨P.forms t, P.contract⟩

def alignment : Alignment (P.source t) := ⟨P.code t, P.ready t, P.law⟩

def reader [Reader C] [DecidableEq (Schema C)] (fuel := 128) : ReaderAt (P.alignment t) (some (P.policy t)) P.types where
  expression w hr hd ns ps := Reconstruction.Expression.Read.read w ns _ _
    ((Instances.proposer w ns).sum ((P.reading t).propose w ns ps (P.withPatterns t).hooks hr hd fuel)).step fuel
  install {_ _ d _} hr _ job := match d, job with
    | ⟨_, .types _⟩, i => some ⟨by
        have h := Proofs.typeJob hr i
        exact ⟨⟨fun j => j.elim0, h, fun j => j.elim0⟩, fun e => Proofs.after h e⟩⟩
    | _, _ => none

variable {P t} {fs} (b : DevelopmentWith (P.policy t) P.types fs) (u : GoalTree (P.alignment t) b.world)

noncomputable def direct : u.Meaning u.claim.origin.types :=
  let w := u.claim.origin
  letI := w.types
  fun δ => Handler.sum (Instances.value (Instances.interpretation (w := w.frame) w.runtime) δ)
    ((P.reading t).meaning w u.saved.ns u.saved.params δ)

/-- Supplies the interpretation premise of `GoalTree.targets` at the
actual origin of each goal, independently of whether it holds. -/
theorem realized : u.Realized (Development.runtime u.claim.origin) (direct b u) := by
  have hr : u.claim.origin.rules.isSome := by rw [← u.claim.extension.rules_eq, b.files.extension.rules_eq]; rfl
  let w := u.claim.origin
  let _ := w.types
  exact ⟨w.dataLaw hr, w.listsLaw hr, fun δ => Realizes.sum
    (Instances.realizes (w := w.frame) w.runtime δ (Instances.ready w u.saved.ns)) ((P.reading t).realizes _ _ _ δ)⟩

/-- Recover an original goal in a given matched history, even when
the concrete assertion fails. -/
theorem goal_of_claim (x : BatchTree (P.source t) t fs (Reconstruction.eraseBuild b))
    (ok : x.Matches (P.alignment t)) {q : Claim b.world} (mem : q ∈ b.claims) :
    ∃ v ∈ goals b x ok, v.claim = q.obligation ∧
      (v.Holds (Development.runtime v.claim.origin) (direct b v) ↔ q.run = true) := by
  obtain ⟨v, hv, eq⟩ := List.mem_map.mp ((goals_eq b x ok).symm ▸ b.obligation_mem mem)
  refine ⟨v, hv, eq, ?_⟩
  rw [← v.origin_iff _ _ (realized b v), ← Development.obligation_origin, eq, Development.concrete_iff]

/-- Use this with `Development.hol_entails`, `hol4_entails` or
`isabelle_entails`. Each premise uses its own original scope. -/
theorem entails_iff (ps : Set (GoalTree (P.alignment t) b.world)) :
    (Development.plain.room (Development.adapted b)).Entails ((fun x => x.claim.sentence) '' ps) u.claim.sentence ↔
      ((∀ x ∈ ps, x.Holds (Development.runtime x.claim.origin) (direct b x)) →
        u.Holds (Development.runtime u.claim.origin) (direct b u)) := by
  have eq (x : GoalTree (P.alignment t) b.world) :=
    (Development.obligation_origin x.claim).trans (x.origin_iff _ _ (realized b x))
  simpa only [eq] using Proofs.pinned b (fun x => x.claim.sentence) ps u

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Prepared
