module

import all Silmaril.Logic.Lem.Shallow.Whole
meta import Lean.Util.CollectAxioms

/-! # Prove a claim about a polymorphic packet in two linked files -/

namespace Silmaril.Logic.Lem.Shallow.WholeExamples
open Core Elaboration Reconstruction Expression.Read
set_option maxRecDepth 6000

def files := lem_files% [
  "client.lem" => "open import Wire
module W = Wire
theorem delivered : forall p x y. if p (Msg x) then p (Msg (route p (x, y))) else true",
  "wire.lem" => "type packet 'a = | Msg of 'a | Stop
val route : forall 'a. (packet 'a -> bool) -> ('a * 'a) -> 'a
let route p pair = match pair with (x,y) -> if p (Msg x) then x else y end"]

def linked := lem_standard% files .hol
theorem exactLink : Standard.linkSources .hol _ = .ok linked := files.standard_ok _

attribute [local irreducible] linked
def certificate := lem_certificate% linked
noncomputable def checked := Matched.ofCertificate linked certificate
example : Whole.readLinked? linked 64 = some certificate := by
  simp only [certificate, Option.some_get]
example : checked.tree = certificate.tree := rfl
def q := lem_goal% linked.development ["Client", "delivered"]
def matrix := lem_matrix% linked q
def route := lem_public% linked ["Client", "W", "route"]

example : route.value.key = ["Wire", "route"] := by lem_rfl
example : ∃ decl, (decl, Job.definition route.value.key route.ns route.spec route.rhs) ∈
    Whole.ChainTree.schedule _ checked.tree.files := checked.public_site route
example : q.claim.body.params.length = 1 := by lem_rfl
example : (checked.goal q).claim = q.claim := checked.goal_eq q
example : Whole.ChainTree.erase _ checked.tree.files = files.val.reverse :=
  (Whole.ChainTree.erase_eq _ checked.tree.files).trans (by lem_rfl)

-- The constructor is a primitive of the checked datatype installation.
def packet : Ty 1 := .named ⟨["Wire"], "packet", 1, 0⟩ Fin.elim0 Ty.param
abbrev Packet (δ : TyEnv 1) := @Val _ linked.prepared.types (fun _ => δ 0) packet
def msg := lem_export% linked.development ["Wire", "Msg"] ⟨1, .arr (.param 0) packet⟩
noncomputable def send (δ : TyEnv 1) : (δ 0).carrier → Packet δ := msg.apply (fun _ => δ 0)
noncomputable def run (δ : TyEnv 1) : (Packet δ → Bool) → ((δ 0).carrier × (δ 0).carrier) → (δ 0).carrier :=
  lem_native% route.value δ

theorem equation (δ : TyEnv 1) (p : Packet δ → Bool) (x y : (δ 0).carrier) :
    run δ p (x, y) = if p (send δ x) then x else y := by lem_rfl

theorem delivery (δ : TyEnv 1) (p : Packet δ → Bool) (x y : (δ 0).carrier) :
    (if p (send δ x) then p (send δ (run δ p (x, y))) else true) = true := by
  rw [equation]
  cases h : p (send δ x) <;> simp [h]

theorem proved : q.Holds := by lem_apply_curried delivery
theorem source : checked.SourceHolds q := (checked.source_iff q).mpr proved
theorem intrinsic : ∀ δ ρ, Combined.Goal.value matrix δ ρ = true := (checked.matrix_iff q matrix).mp source
theorem targets : TargetsHold linked.development := by lem_targets [proved]

example : ∀ u ∈ Whole.goals linked.development checked.tree checked.agrees,
    u.Holds (Development.runtime u.claim.origin) (Combined.Guarded.goalMeaning u) := checked.targets_iff.mp targets

-- The other selection uses the same files and the same handwritten proof.
def isa := lem_standard% files .isabelle
noncomputable def other := lem_whole% isa
def same := lem_goal% isa.development ["Client", "delivered"]
theorem reused : same.Holds := by lem_apply_curried delivery
example : other.SourceHolds same := (other.source_iff same).mpr reused
example : TargetsHold isa.development := by lem_targets [reused]

-- Missing installation contract, invented spelling, and a replacement
-- with the same Boolean meaning as the proved matrix.
example : ((Whole.Reader.ordinary _).files? linked.development.files rfl).isSome = false := by lem_rfl
example : ((Whole.Datatypes.reader linked.prepared).files? linked.development.files rfl).isSome = false := by lem_rfl
example : (publicBody? linked ["Wire", "deliver"]).isSome = false := by lem_rfl
example : (checked.goal? ["Wire", "delivered"]).isSome = false := by
  rw [← Option.isSome_map (f := Whole.GoalTree.claim), checked.lookup]
  lem_rfl

theorem forged :
    (Combined.At.reader linked.prepared (Combined.origin linked q.claim) q.claim.body.params q.claim.scope 32
      q.claim.body.locals q.claim.body.ctx q.claim.body.matrix (.bool true)).isSome = false := by lem_rfl

-- An installed class value uses the lexical reader and its ordered dictionary arguments.
def methods := lem_files% ["gate.lem" =>
  "class (Test 'a) val accepts : 'a -> bool end
   let valid x = accepts x
   instance (Test bool) let accepts b = b end
   lemma ok : forall p x. if p x then valid (p x) else true"]
def gates := lem_standard% methods .isabelle
example : Standard.linkSources .isabelle _ = .ok gates := methods.standard_ok _

attribute [local irreducible] gates
def valid := lem_qualified% gates ["Gate", "valid"]
noncomputable def test (δ : TyEnv 1) : (((δ 0).carrier → Bool) × Bool) → (δ 0).carrier → Bool :=
  lem_native% valid.source.value δ

theorem accepts (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x : (δ 0).carrier) :
    test δ (p, false) x = p x := by lem_rfl

example : ((Whole.Datatypes.reader gates.prepared).files? gates.development.files rfl).isSome = false := by lem_rfl

-- The default covers the class, the inferred value and the later instance.
noncomputable def whole := lem_whole% gates
def ok := lem_goal% gates.development ["Gate", "ok"]
abbrev truth : TyEnv 1 := fun _ => ⟨Bool, false⟩
theorem identity (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x : (δ 0).carrier) :
    (if p x then test truth (id, false) (p x) else true) = true := by
  rw [accepts]
  cases p x <;> rfl

theorem holds : ok.Holds := by lem_apply_curried identity
theorem original : whole.SourceHolds ok := (whole.source_iff ok).mpr holds
theorem classTargets : TargetsHold gates.development := by lem_targets [holds]

-- A new Boolean instance changes the answer to valid true. Keep the
-- earlier proof at its original scope and check only the new jobs.
def provider := lem_files% ["provider.lem" => "open import Gate
instance (Test bool) let accepts b = false end
assert changed : if valid true then false else true"]
def suffix := lem_suffix% gates provider gates.prepared.hooks
def extended := provider.cachedAfter gates ⟨_, suffix.property⟩
example : Standard.linkAfter gates _ = .ok extended := provider.cachedAfter_ok gates ⟨_, suffix.property⟩
def later := lem_certificate% suffix.val after gates using (Whole.standardReader gates.prepared 64)
noncomputable def joined := whole.append (MatchedBuild.ofCertificate later)
def changed := lem_goal% suffix.val ["Provider", "changed"]
theorem nowFalse : changed.Holds := by
  lem_apply_curried (show ∀ _ : TyEnv 0, true = true from fun _ => rfl)
theorem allScopes : TargetsHold extended.development :=
  (TargetsHold.append_iff _ _).mpr ⟨classTargets, by lem_targets [nowFalse]⟩
def saved := NamedObligation.ofEquation (ok.append_eq suffix.val)
theorem beforeOverride : joined.SourceHolds saved := (joined.source_iff saved).mpr (allScopes.goal saved)

run_cmd do
  for n in [``exactLink, ``checked, ``Matched.lookup, ``Matched.targets_iff, ``Matched.source_iff, ``intrinsic, ``targets, ``reused,
      ``forged, ``accepts, ``original, ``classTargets, ``beforeOverride] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Shallow.WholeExamples
