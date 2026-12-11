module

import all Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.SizeTests
import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Imports
import Silmaril.Logic.Lem.Reconstruction.Language.Install
meta import Lean.Util.CollectAxioms

/-! # Whole-file rigid list modes at every vector width -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.SizeTests
open Core Elaboration
open scoped Shallow
noncomputable section

private abbrev pos : Position ms := ⟨(0 : Fin 1), (0 : Fin 1)⟩
private abbrev profile : Numeric.Class.Qualified := ⟨⟨⟨[], ["n"]⟩, [], .arr V (.list V)⟩, []⟩

private theorem onlyPos (p : Position ms) : p = pos := by
  obtain ⟨i, j⟩ := p; cases Fin.eq_zero i; cases Fin.eq_zero j; rfl

private def modes : Modes group where
  requested := ⟨pos⟩
  only i := by cases Fin.eq_zero i; exact ⟨rfl, rfl⟩
  distinct := by decide +kernel
  fresh p := by cases onlyPos p; exact ⟨⟨rfl, rfl, rfl, rfl⟩, by lem_rfl⟩
  calls _ k := by cases Fin.eq_zero k; exact ⟨[], .guard .bool⟩
  arguments k e h := by
    cases Fin.eq_zero k
    cases h with
    | head => exact .ident (by decide)
    | tail _ h => cases h with
      | head => exact .ident (by decide)
      | tail _ h => cases h
  mode _ p := by
    cases onlyPos p
    exact (Indreln.Source.readMode none 2 ((ms.get pos.1).functions.get pos.2).2).toOption.get (by lem_rfl)
  lists _ p := by cases onlyPos p; exact ⟨by lem_rfl, by lem_rfl⟩
  unambiguous _ := .nil
  body _ := profile.plain.scheme.body
  site _ p := by cases onlyPos p; lem_rfl

private def installed (t) (on : selected t .all = true) : Installed t {} s decl modes.publication modes.publish :=
  ⟨plan, .rigidModes group modes on, trees⟩

private abbrev outline : Outline :=
  ⟨"Probe", s.install modes.publication decl.val, [.install s decl modes.publication]⟩

private def supplier (t : Surface.Target) (on : selected t .all = true) : FileTree (selection t) [] {} file outline modes.publish where
  boundary := ⟨by lem_rfl, rfl, by decide +kernel⟩
  block := .step (xs := outline.jobs) (ys := []) decl
    (.install rfl on rfl (by lem_rfl) rfl (by intro h; contradiction) rfl)
    (.install on rfl) (.done (.done rfl rfl rfl))
  trace := .cons (.install (installed t on)) (.nil _)

theorem whole (t : Surface.Target) (on : selected t .all = true) :
    FileTyped (selection t) [] {} file outline modes.publish ∧ (supplier t on).erase = file :=
  ⟨fileTyped_iff.mpr ⟨supplier t on⟩, (supplier t on).erase_eq⟩

private abbrev basis : Basis D :=
  {external := {tokens := (Inputs.unused D).tokens}, ops := (Inputs.unused D).ops}

private abbrev Op (q : Numeric.Class.Qualified) :=
  ∀ (ν : Qualified.Width q) (δ : TyEnv q.plain.params.types.length), @Val _ D δ (q.lower.scheme.body.erase ν.val)

private def predicate : Op (headers.spec 0) := fun ν δ =>
  let n := ν.val (0 : Fin 1)
  Indreln.characteristic ((block n).block.denotes w.runtime δ) (0 : Fin 1)

private def modeOp : Op profile := fun ν δ =>
  let n := ν.val (0 : Fin 1)
  (prog n).runtime _ (.extra (specialized n).generated (solve n)) δ

private def ops (q : Numeric.Class.Qualified) : Op q :=
  if h : q = profile then h.symm ▸ modeOp
  else if h : q = headers.spec 0 then h.symm ▸ predicate
  else fun _ δ => (@Ty.denote _ D δ _).point

private def table (u : Store) : Valuation D u where
  plain t _ δ := (@Ty.denote _ D δ t.body).point
  qualified
    | _, .family _ q _ ν ok, δ => ops q ⟨ν, ok⟩ δ
    | t, _, δ => (@Ty.denote _ D δ t.body).point

private abbrev after := table modes.publish

private theorem mode_eq (n : Nat) : modes.observe pos after (point n) = modeOp (point n).width Fin.elim0 := by
  change ops profile (point n).width Fin.elim0 = _
  simp [ops]

private theorem predKey : (Numeric.Class.signatures modes.publish.numeric).lookup ["Probe", "R"] =
    some (headers.spec 0) := by lem_rfl

private theorem publicKey (n : Nat) : group.header.Public s (Indreln.Source.memberNames ms) after.plain
    after.qualified Fin.elim0 (point n).width (fun _ => predicate (point n).width Fin.elim0) := by
  intro i; cases Fin.eq_zero i
  refine ⟨predKey, ?_⟩
  have ne : headers.spec 0 ≠ profile := by decide +kernel
  change ops (headers.spec 0) (point n).width Fin.elim0 = _
  simp [ops, ne]

private theorem allWidths (ν : group.header.Index) : ∃ n, ν = (point n).width :=
  ⟨ν.val (0 : Fin 1), Subtype.ext (funext fun i => by cases Fin.eq_zero i; rfl)⟩

private theorem realized : modes.Realized trees basis.inputs before after value := by
  intro ν δ
  obtain ⟨n, rfl⟩ := allWidths ν
  have eq : δ = Fin.elim0 := funext fun i => i.elim0
  cases eq
  refine ⟨_, publicKey n, fun ds => ?_⟩
  have same : ds = (point n).dictionaries := funext fun i => i.elim0
  cases same
  refine ⟨w, rfl, bs n, block n, specialized n, prog n, agrees n, (checked .hol rfl n).ordered, ?_, ?_⟩
  · have peers : group.predicates (point n).width Fin.elim0
        (group.header.apply (point n).width Fin.elim0 (fun _ => predicate (point n).width Fin.elim0)
          (point n).dictionaries) = Indreln.characteristic ((block n).block.denotes w.runtime Fin.elim0) := by
      funext i; cases Fin.eq_zero i; rfl
    erw [peers, Indreln.relations_characteristic]
    exact eq_of_heq (Context.back_heq (specialized n).layout _ _)
  · intro p; cases onlyPos p
    exact ⟨⟨(0 : Fin 1), (0 : Fin 1)⟩, ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩, heq_of_eq (mode_eq n)⟩

private theorem installation (t : Surface.Target) (on : selected t .all = true) :
    (installed t on).Means basis before after := by
  refine ⟨⟨(fun _ _ x _ => nomatch x), fun {a} {x} _ _ => (Qualified.noSlot x).elim⟩, ?_⟩
  exact (installed t on).header.sound (trees := some trees) realized

/-- No search, method, or carrier hypothesis is left to the client. -/
theorem modeled :
    (supplier .hol rfl).Models basis before after [] ∧ (supplier .isabelle rfl).Models basis before after [] :=
  ⟨⟨after, [], installation .hol rfl, ⟨rfl, rfl⟩, rfl⟩,
   ⟨after, [], installation .isabelle rfl, ⟨rfl, rfl⟩, rfl⟩⟩

private def client := (lem_files% ["client.lem" =>
"import Probe
val generic : forall ''n. vector bool ''n -> list (vector bool ''n)
let generic = Probe.solve
"]).val[0]'(by decide)

private abbrev reg := outline.register []
private abbrev initial := (selection .hol).scope reg client "Client"
private abbrev opened := initial.useModules .importOnly [outline.finalScope.exports]
private abbrev spec := client.decls[1]'(by decide)
private abbrev binding := client.decls[2]'(by decide)
private abbrev ty := (match spec.val with | .spec _ _ ty => some ty | _ => none).get (by lem_rfl)
private abbrev reservation := Qualified.sizePublication ty "generic" none profile
private abbrev pre := opened.install reservation spec.val
private abbrev temp := Qualified.record modes.publish (.pending ["Client", "generic"] profile)
private abbrev pub : Publication := {families := ["generic"]}
private abbrev out := Qualified.record temp (.signature ["Client", "generic"] profile)

private theorem typedSig : Qualified.Specifies modes.publish opened.visible ty profile := by
  let a := (Numeric.Source.signatureIn opened.visible 32 ty).toOption.get (by lem_rfl)
  have e : a.val = profile.plain := by lem_rfl
  exact ⟨e ▸ a.property, .nil, .nil⟩

private def signed (t) : Installed t modes.publish opened spec reservation temp :=
  ⟨Plan.empty _ rfl, .qualified (.sizeSpec profile ⟨by lem_rfl, rfl, rfl, by lem_rfl⟩ (by decide) typedSig),
    fun i => i.elim0⟩

private abbrev b := (match binding.val with | .value (.plain _ b) => some b | _ => none).get (by lem_rfl)
private abbrev path := (match b.body.val with | .ident p => some p | _ => none).get (by lem_rfl)
private abbrev binder := (match b.head with | .value p => simple p | _ => none).get (by lem_rfl)
private def body : Qualified.SizeBody profile temp pre b "generic" := fun _ =>
  .value (x := binder.1) (ann := none) rfl rfl (.inr (.inl (by lem_rfl))) (by intro _ h; cases h) (by intro _ h; cases h)

private def reference (ν : Qualified.Width profile) :
    Qualified.RigidRef temp [] (Qualified.sizes profile ν.val) [] Fin.elim0 (profile.plain.scheme.body.erase ν.val) :=
  ⟨["Probe", "solve"], modes.marked pos, profile, modes.seen pos, ν, [], rfl, fun i => i.elim0, fun i => i.elim0⟩

private theorem resolves : pre.visible.Resolves (components path) ["Probe", "solve"] :=
  .child (m := outline.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl))

private def useMode (ν : Qualified.Width profile) : (body ν).demand.Term temp pre.visible b.body.val :=
  ⟨.form (.inr (.inr (.rigid (p := path) (reference ν) rfl resolves))) (fun i => i.elim0), fun i => i.elim0⟩

private def wrapped (t) : Installed t temp pre binding pub out :=
  ⟨Qualified.sizePlan (q := profile) ⟨(point 0).width⟩ body,
   .qualified (.sizeValue profile _ body ⟨rfl, rfl, rfl, by lem_rfl⟩ ⟨rfl, by decide, by lem_rfl, by lem_rfl⟩),
   Fin.cases useMode fun i => i.elim0⟩

private abbrev second : Outline :=
  ⟨"Client", pre.install pub binding.val, [.install opened spec reservation, .install pre binding pub]⟩

private def reader (t : Surface.Target) (on : selected t .all = true) :
    FileTree (selection t) reg modes.publish client second out where
  boundary := ⟨by lem_rfl, by lem_rfl, by decide +kernel⟩
  block := .step (u := opened) (xs := []) (ys := second.jobs) (client.decls[0]'(by decide))
    (.modules (.cons (.child (by lem_rfl) (.here outline.finalScope.exports)) .nil)) .modules
    (.step (xs := [.install opened spec reservation]) (ys := [.install pre binding pub]) spec
      (.install rfl rfl rfl (by lem_rfl) rfl (by intro h; contradiction) rfl) (.install rfl rfl)
      (.step (xs := [.install pre binding pub]) (ys := []) binding
        (.install rfl on rfl (by lem_rfl) rfl (by intro h; contradiction) rfl) (.install on rfl)
        (.done (.done rfl (by lem_rfl) rfl))))
  trace := .cons (.install (signed t)) (.cons (.install (wrapped t)) (.nil _))

private def linked (t) (on : selected t .all = true) :
    ChainTree (selection t) [] {} [file, client] (second.register reg) out :=
  .cons (supplier t on) (.cons (reader t on) (.nil _ _))

private theorem retains (u v : Store) : (table u).Retains (table v) :=
  ⟨fun _ _ _ _ => rfl, by intro _ x y e; cases e <;> rfl⟩

private theorem wrapper (t : Surface.Target) : (wrapped t).Means basis (table temp) (table out) := by
  refine ⟨retains _ _, by lem_rfl, ?_⟩
  intro ν δ ds
  rfl

theorem linked_model (t) (on : selected t .all = true) :
    (linked t on).erase = [file, client] ∧ (linked t on).Models basis before (table out) [] := by
  refine ⟨(linked t on).erase_eq, after, [], [], ⟨after, [], installation t on, ⟨rfl, rfl⟩, rfl⟩, ?_, rfl⟩
  refine ⟨_, [], [], ?_, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨table temp, [], ⟨retains _ _, trivial⟩, ⟨table out, [], wrapper t, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-- In any model of these two installations, the charged occurrence
identifies a single assignment satisfying the original search law. -/
theorem charged (t) (on : selected t .all = true) (n : Nat) (B : Valuation D modes.publish) (C : Valuation D temp)
    (producer : (installed t on).Means basis before B) (promise : (signed t).Means basis B C) :
    ∃! pt, modes.Reads pos (reference (point n).width) Fin.elim0 (fun i => i.elim0) pt ∧
      HEq (Demand.denote (useMode (point n).width).val basis.inputs C Fin.elim0 (fun i => i.elim0))
        (modes.observe pos B pt) ∧ modes.At trees basis.inputs before B value pt := by
  have law := ((Installed.rigidModes_iff group modes on trees basis before B).mp producer).2
  let xs := Language.Trace.cons (.install (signed t)) (.nil _)
  have ok : xs.Models basis B C [] := ⟨C, [], promise, ⟨rfl, rfl⟩, rfl⟩
  exact law.read pos C ((modes.saved pos B).trace ok) (reference (point n).width) rfl Fin.elim0 (fun i => i.elim0)

/-- The typed RHS in the importing file reads the indexed symbol. -/
theorem imported_mode (n : Nat) (x : Fin n → Bool) :
    Demand.denote (useMode (point n).width).val basis.inputs (table temp) Fin.elim0 (fun i => i.elim0) x = [x] := by
  change (modes.observe pos after (point n)) x = [x]
  rw [mode_eq]
  exact singleton n x

theorem wrong_width (n k : Nat) (bad : n ≠ k) :
    ¬ modes.Reads pos (reference (point n).width) Fin.elim0 (fun i => i.elim0) (point k) := by
  intro h
  exact bad (congrArg (fun v : Qualified.Width profile => v.val (0 : Fin 1)) (eq_of_heq h.width))

run_cmd do
  for n in [``whole, ``modeled, ``linked_model, ``charged, ``imported_mode, ``wrong_width, ``Modes.sound, ``Modes.Means.read] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.SizeTests
