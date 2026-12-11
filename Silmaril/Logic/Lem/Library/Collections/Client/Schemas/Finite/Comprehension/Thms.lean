module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Sound

/-! # Saved Lem set operations on arbitrary carriers and polymorphic obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
open Core Elaboration Literals Equations
open Standard.VerifiedTargets.Emitted.Comparison (match?)

variable {w : World} (h : Carriers w.types) {L : LogicLib w} {k : Codec w} {Q : Full w}

theorem big_spec (z : Big L k Q) (δ : TyEnv 1) (B : Bool) (xs : @Val 1 w.types δ (set Pred)) :
    h.elts δ Var (w.runtime _ z.sym δ B xs) = {x | ∃ s ∈ h.elts δ Pred xs, x ∈ h.elts δ Var s} :=
  Proofs.big_spec h L k Q z δ B xs

variable (δ : TyEnv 2) (B C : Bool) (s : @Val 2 w.types δ (set left))

theorem image_spec (z : Image L k Q) (f : (δ 0).carrier → (δ 1).carrier) :
    h.elts δ right (w.runtime _ z.sym δ B C f s) = f '' h.elts δ left s :=
  Proofs.image_spec h L k Q δ B C s z f

theorem sigma_spec (z : Sigma L k Q) (f : (δ 0).carrier → @Val 2 w.types δ (set right)) :
    h.elts δ both (w.runtime _ z.sym δ B C s f) =
      {p | p.1 ∈ h.elts δ left s ∧ p.2 ∈ h.elts δ right (f p.1)} :=
  Proofs.sigma_spec h L k Q δ B C s z f

theorem cross_spec (z : Cross L k Q) (t : @Val 2 w.types δ (set right)) :
    h.elts δ both (w.runtime _ z.sym δ B C s t) = (h.elts δ left s).prod (h.elts δ right t) :=
  Proofs.cross_spec h L k Q δ B C s z t

theorem flattened_spec {u : Big L k Q} {m : Image L k Q} {arg : Term w.frag bindCtx .bool}
    (z : Bind L k Q u m arg) (f : (δ 0).carrier → @Val 2 w.types δ (set right)) :
    h.elts δ right (w.runtime _ z.sym δ B C f s) = {y | ∃ x ∈ h.elts δ left s, y ∈ h.elts δ right (f x)} :=
  Proofs.flattened_spec h L k Q δ B C s z f

variable {D : TypeModel} (j : Carriers D) (m : Symbol w .member) (ok : Realized .member (Schemas.member j) w.frame)

include ok in
theorem big_valid (u : Big L k Q) (z : Term w.frag bigCtx .bool) :
    (bigLaw L k Q u m z).holds (Development.runtime w) :=
  Proofs.big_valid L k Q j m ok u z

include ok in
theorem sigma_valid (u : Sigma L k Q) (z : Term w.frag sigmaCtx .bool) :
    (sigmaLaw L k Q u m z).holds (Development.runtime w) :=
  Proofs.sigma_valid L k Q j m ok u z

include h in
theorem cross_valid (on : w.rules.isSome) (u : Sigma L k Q) (c : Cross L k Q) {key : Key}
    {e : Choice.Structural L Q} {eq : Choice.SetEqual L Q e}
    (f : Choice.Factory L Q eq key) (z : Term w.frag crossCtx .bool) :
    (crossLaw L k Q u c f z).holds (Development.runtime w) :=
  Proofs.cross_valid h L k Q on u c f z

/-- Propose a hidden SetType dictionary for a constructed type. The
enclosing comparison checks its exact occurrence and type arguments. -/
def dictionary? {n d} (Γ : Ctx n d) (xs : List (Ref w.frag n)) : Option (Term w.frag Γ .bool) :=
  xs.findSome? fun r => (Core.Linked.global r).check Γ .bool

def flattened? (u : Big L k Q) (f : Image L k Q) :
    Option ((z : Term w.frag bindCtx .bool) × Bind L k Q u f z) := do
  let body ← w.bodyAt ["Set","bigunionMap"]
  let ⟨⟨2, _⟩, t⟩ := body.expansion | none
  let z ← dictionary? bindCtx (ToHOL.refs t)
  return ⟨z, ← match? _ (flattened L k Q u f z)⟩

inductive Site where
  | big | sigma | cross

def Site.key : Site → Key
  | .big => ["Set","bigunion_in"]
  | .sigma => ["Set","Sigma_2"]
  | .cross => ["Set","cross_by_sigma"]

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types) (g : Carriers b.world.types)

def rule? (i : Site) (x : Sentence b.world.frag) : Option (Valid b.world) := do
  let L := logic p b
  let k := codec p b part
  let _ := b.world.types
  let on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  match i with
  | .big =>
    let ⟨1, _, _, v⟩ := x | none
    let z ← dictionary? bigCtx (ToHOL.refs v)
    let Q ← full? b.world ["Set","bigunion"]
    let u ← match? ["Set","bigunion"] (big L k Q)
    let m ← symbol? b.world .member
    if ok : b.files.jobs.any (installs .member) then
      return ⟨_, big_valid p.carriers m (Laws.member_import b imports ok) u z⟩
    else none
  | .sigma =>
    let ⟨2, 6, _, v⟩ := x | none
    let .app (.app _ (.app (.app (.app _ arg) _) _)) _ := v.erase | none
    let z ← arg.check sigmaCtx .bool
    let Q ← full? b.world ["Set","sigma"]
    let s ← match? ["Set","sigma"] (sigma L k Q)
    let m ← symbol? b.world .member
    if ok : b.files.jobs.any (installs .member) then
      return ⟨_, sigma_valid p.carriers m (Laws.member_import b imports ok) s z⟩
    else none
  | .cross =>
    let ⟨2, 4, _, v⟩ := x | none
    let .app (.app (.app _ (.app _ arg)) _) _ := v.erase | none
    let z ← arg.check crossCtx .bool
    let Q ← full? b.world ["Set","cross"]
    let s ← match? ["Set","sigma"] (sigma L k Q)
    let c ← match? ["Set","cross"] (cross L k Q)
    let e ← match? Basic.Op.structural.key (Basic.structural L Q)
    let f ← Choice.method? ["Set","setEqual"] (Choice.setBody L Q e)
    let factory ← match? (← Choice.factoryKey? b.world) (Choice.factory L Q f)
    return ⟨_, cross_valid g on s c factory z⟩

def prove? (i : Site) : Option (Certificate b i.key) :=
  certify? b i.key (rule? b imports part g i)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
