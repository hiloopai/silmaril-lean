module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link
public import Silmaril.Logic.Lem.Datatype.Patterns.Read
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Link

/-! # Original definitions and claims in the designated W-type model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Prepared
open Elaboration Reconstruction.Whole
variable {C : Description} [Labels.Carriers C] [Labels.View C] {P : Prepared C} {t : Surface.Target}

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

def source : Reconstruction.Whole.Profile := ⟨(P.reading t).Form, P.contract⟩

def alignment : Alignment (P.source t) := ⟨(P.reading t).code, (P.reading t).ready, P.law⟩

def reader [Reader C] [DecidableEq (Schema C)] (fuel := 128) : ReaderAt (P.alignment t) (some (P.policy t)) P.types where
  expression w hr hd ns ps := Reconstruction.Expression.Read.read w ns _ _
    ((P.reading t).propose w ns ps (P.withPatterns t).hooks hr hd fuel).step fuel
  install {_ _ d _} hr _ job := match d, job with
    | ⟨_, .types _⟩, i => some ⟨by
        have h := Proofs.typeJob hr i
        exact ⟨⟨fun j => j.elim0, h, fun j => j.elim0⟩, fun e => Proofs.after h e⟩⟩
    | _, _ => none

variable {P t} {fs} (b : DevelopmentWith (P.policy t) P.types fs) (u : GoalTree (P.alignment t) b.world)

noncomputable def direct : u.Meaning u.claim.origin.types :=
  (P.reading t).meaning u.claim.origin u.saved.ns u.saved.params

/-- Supplies the interpretation premise of `GoalTree.targets` at the
actual origin of each goal, independently of whether it holds. -/
theorem realized : u.Realized (Development.runtime u.claim.origin) (direct b u) := by
  have hr : u.claim.origin.rules.isSome := by rw [← u.claim.extension.rules_eq, b.files.extension.rules_eq]; rfl
  exact ⟨u.claim.origin.dataLaw hr, u.claim.origin.listsLaw hr, (P.reading t).realizes _ _ _⟩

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
