module

import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Thms
import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesRead
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Indexed target representations on parsed source -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Tests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 32768

private def parts (d : Surface.Decl) : Option (Surface.Path × List Surface.Name × Surface.Expr) :=
  match d.val with
  | .directive (.termRep _ _ p xs (.replacement e)) => some (p, xs, e)
  | _ => none

namespace Function

private def files := lem_files% ["rep.lem" => "class (Test 'a)
  val test : 'a -> bool
end
val pick : forall 'a ''n. Test 'a => vector 'a ''n -> bool
declare hol target_rep function pick xs = `Backend.pick` xs"]

private def ds := files.val[0]'(by decide) |>.decls
private def spec := ds[1]'(by decide)
private def decl := ds[2]'(by decide)
private def written := (parts decl).get (by decide)
private def ty := (match spec.val with | .spec _ _ a => some a | _ => none).get (by decide)
private def p := written.1
private def formal := written.2.1[0]'(by decide)
private def e := written.2.2

private abbrev k := ["Rep", "pick"]
private abbrev cls : Classes.Class := ⟨["Rep", "Test"], [("test", .arr (.param 0) .bool)], false⟩
private abbrev sig : Numeric.Source.Signature :=
  ⟨⟨["a"], ["n"]⟩, [], .arr (.vector (.param 0) (.var 0)) .bool⟩
private abbrev q : Numeric.Class.Qualified := ⟨sig, [.ordinary ⟨cls, 0⟩]⟩
private def initial : Scope := {path := ["Rep"], visible := Numeric.Source.initial, adapted := true}
private def methods := match (ds[0]'(by decide)).val with | .classDef _ _ _ ms => ms | _ => []
private def start := initial.install (Classes.Adapter.classNames initial "Test" methods) (ds[0]'(by decide)).val
private def base : Store := {ordinary := [.cls cls [0]], tokenFamilies := [("Backend.pick", sig)]}
private def s := start.install (Qualified.sizePublication ty "pick" none q) spec.val
private def g := Qualified.record base (.pending k q)
private def out := Qualified.record g (.signature k q)

private theorem formed : Qualified.Specifies base start.visible ty q := by
  let raw := Numeric.Source.signatureIn start.visible 12 (Classes.Source.withoutClasses ty)
  have eq : raw.toOption.map Subtype.val = some sig := by lem_rfl
  obtain ⟨a, _, h⟩ := Option.map_eq_some_iff.mp eq
  have ok : Numeric.Source.SpecifiesIn start.visible (Classes.Source.withoutClasses ty) sig := h ▸ a.property
  exact ⟨ok, .ordinary rfl rfl rfl .nil, by decide⟩

example : Qualified.Rule .hol base start spec (Qualified.sizePublication ty "pick" none q) g (Plan.empty _ rfl) :=
  .sizeSpec q ⟨rfl, rfl, rfl, rfl⟩ (by decide) formed

private def pending : Subject .hol g s p [formal] e .function sig {families := ["pick"]} out :=
  .pending (x := "pick") q (.replacement rfl (.value (.here _) rfl rfl) (by decide) rfl)
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- A matching public type does not license a different spelling. -/
example (a : Scheme) : ¬ Extras.DeclaredToken g "Backend.other" a := by
  intro seen
  cases seen with
  | plain h => exact List.not_mem_nil h
  | indexed _ h _ => exact (by decide : "Backend.other" ≠ "Backend.pick") (congrArg Prod.fst (List.mem_singleton.mp h))

private abbrev V (ν : Width sig) : Ty 1 := Numeric.Vector.vec (.param 0) (ν.val 0)
private def template (ns : Namespace) : Template ns .function [formal] e sig where
  sizes := by decide
  unique := by decide
  populated := ⟨fun _ => 0, fun _ h => nomatch h⟩
  fits _ := ⟨rfl, Nat.le_refl _, by decide, rfl⟩
  input ν := ⟨["xs"], Ctx.push Fin.elim0 (V ν), .bool⟩
  opening _ := .lam (by decide) ⟨formal, none, rfl, rfl, by simp⟩ .here

private def arg := (match e.val with
  | .app _ ⟨_, .ident x⟩ => some x
  | _ => none).get (by decide)

private def terms {G : Store} (sc : Scope) (seen : ("Backend.pick", sig) ∈ G.tokenFamilies) :
    ((template sc.visible).plan decl.span .hol p).Terms G sc := Fin.cases (fun ν =>
  let tok := quotation (ns := sc.visible) seen ν ["xs"] (Ctx.push Fin.elim0 (V ν))
  ⟨.app tok.val (.var (ps := sig.params.types) (ls := ["xs"]) (Γ := Ctx.push Fin.elim0 (V ν))
    (p := arg) (i := 0) rfl rfl), tok.property, trivial⟩) fun i => i.elim0

private def fresh : Installed .hol g s decl {families := ["pick"]} out :=
  ⟨_, .settings (.indexed (template _) pending), terms s (.head _)⟩

example : Installs .hol g s decl {families := ["pick"]} out := installs_iff.mpr ⟨fresh⟩

-- Read the identical operand as an override of a live source binding.
private def impl := lem_files% ["rep.lem" => "let pick xs = true"]
private def prior := s.install {families := ["pick"]} (impl.val[0]'(by decide) |>.decls[0]'(by decide)).val
private def live : Subject .hol out prior p [formal] e .function sig (Directives.Linker.annotateKey k) out :=
  .live (k := k) q (.replacement rfl (.value (.here _) rfl rfl) (by decide) rfl) rfl (.inl rfl)

private def override : Installed .hol out prior decl (Directives.Linker.annotateKey k) out :=
  ⟨_, .settings (.indexed (template _) live), terms prior (.head _)⟩

variable {D : TypeModel} (I : Basis D) (B : Valuation D out)

private theorem close_quote {G : Store} (sc : Scope) (seen : ("Backend.pick", sig) ∈ G.tokenFamilies)
    (A : Valuation D G) (ν : Width sig) :
    closed ((template sc.visible).opening ν)
      (Demand.denote ((terms sc seen) (0 : Fin 1) ν).val I.inputs A) =
      I.external.tokens "Backend.pick" ⟨_, sig.scheme.body.erase ν.val⟩ := by
  funext δ x
  exact congrFun (quotation_denote (ns := sc.visible) (ls := ["xs"]) seen ν (Ctx.push Fin.elim0 (V ν))
    I.inputs A δ ((show Env δ Fin.elim0 from fun i => i.elim0).push x)) x

private theorem live_equation (A : Valuation D out) :
    override.Means I A B ↔ A.Retains B ∧ FamilyAgrees k q B.qualified
      (fun ν => I.external.tokens "Backend.pick" ⟨_, sig.scheme.body.erase ν.val⟩) :=
  and_congr_right fun _ => iff_of_eq (congrArg (FamilyAgrees k q B.qualified)
    (funext (close_quote I prior (.head _) A)))

/-- A well-typed token that returns false even once cannot replace a
source definition returning true for that dictionary and vector. -/
example (A : Valuation D out) (ν : Width sig) (δ : TyEnv 1)
    (ds : Curried.Args δ (Qualified.domains q ν.val)) (x : Val δ (V ν))
    (source : A.qualified _ (.family k q rfl ν.val ν.property) δ (ds 0) x = true)
    (token : I.external.tokens "Backend.pick" ⟨_, sig.scheme.body.erase ν.val⟩ δ x = false) :
    ¬override.Means I A B := by
  intro ok
  obtain ⟨old, eq⟩ := (live_equation I B A).mp ok
  obtain ⟨_, h⟩ := (family_stable old _).mpr eq
  exact Bool.noConfusion (source.symm.trans ((congrFun (h ν δ ds) x).trans token))

-- A concrete assignment for the foreign implementation and its token.
-- This comparison is at the pending specification, before any live override.
private def points (G : Store) : Valuation (Numeric.Vector.types .unit) G :=
  ⟨fun t _ δ => (@Ty.denote _ (Numeric.Vector.types .unit) δ t.body).point,
   fun t _ δ => (@Ty.denote _ (Numeric.Vector.types .unit) δ t.body).point⟩
private def inputs : Basis (Numeric.Vector.types .unit) :=
  {external := {tokens := (Inputs.unused _).tokens}, ops := (Inputs.unused _).ops}

private theorem fresh_means : fresh.Means inputs (points g) (points out) := by
  let _ := Numeric.Vector.types .unit
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ => rfl⟩, family_of_curry (q := q) (k := k) rfl ?_⟩
  intro ν δ
  exact (congrArg (fun f => Curried.curry δ (Qualified.domains q ν.val) _ (fun _ => f δ))
    (close_quote inputs s (.head _) (points g) ν)).symm

end Function

namespace Record
noncomputable section

private def files := lem_files% ["row.lem" => "type row ''n = <| first : vector bool ''n; other : vector bool ''n |>
declare isabelle target_rep field first = `Backend.first`"]

private def ds := files.val[0]'(by decide) |>.decls
private def row := ((match (ds[0]'(by decide)).val with | .types a => a | _ => [])[0]'(by decide))
private def decl := ds[1]'(by decide)
private def written := (parts decl).get (by decide)
private def p := written.1
private def e := written.2.2
private def start : Scope := {path := ["Row"], visible := Numeric.Source.initial, adapted := true}
private def group := (Datatypes.read? {} start [row]).get (by decide +kernel)
private def s := start.install group.pub (ds[0]'(by decide)).val
private def f : Selector .isabelle s p where
  owner := start.path
  decl := row
  slot := ⟨0, by decide⟩
  env := group.scope
  member := group.field ⟨row, .head _⟩ ⟨0, by decide⟩
  key := ["Row", "first"]
  label := rfl
  found := by lem_rfl
  source := ⟨s.visible, [row], .here _, .head _, .head _, by lem_rfl, by lem_rfl⟩
  free := by lem_rfl

private def g : Store := {tokenFamilies := [("Backend.first", f.sig)]}
private def template : Template s.visible .field [] e f.sig where
  sizes := by decide
  unique := by decide
  populated := ⟨fun _ => 0, fun _ h => nomatch h⟩
  fits _ := ⟨rfl, Nat.zero_le _, .nil, rfl⟩
  input ν := .start (f.sig.scheme.body.erase ν.val)
  opening _ := .here

private def field : Installed .isabelle g s decl (Directives.Linker.annotateKey f.key) g where
  plan := template.plan decl.span .isabelle p
  header := .settings (.indexed template (.field f))
  terms := Fin.cases (fun ν => quotation (text := "Backend.first") (.head _) ν [] Fin.elim0)
    fun i => i.elim0

example : Installs .isabelle g s decl (Directives.Linker.annotateKey f.key) g := installs_iff.mpr ⟨field⟩

private def P := (Shallow.success
  (Datatype.Adapter.prepare .isabelle (Numeric.Vector.types .unit) files.val [Numeric.vectorHead]
    (Datatype.Source.Env.initial.external [] "vector" Numeric.Source.vectorProfile)) (by decide +kernel)).val
private def entry := (P.lookupField rfl f.key).get (by lem_rfl)
private def project : Projection f P P.types where
  model := rfl
  active := entry.1
  field := entry.2
  found := by lem_rfl
  position := by lem_rfl
  head := by lem_rfl

private theorem typed : project.Typed := by
  intro ν
  lem_rfl

/-- Neither an absent allocation nor a different same-typed slot
can fulfill the structural rule. -/
example (I : Basis P.types) (A : Valuation P.types g) (h : I.external.records = none) :
    ¬field.Means I A A := by
  rintro ⟨_, _, hp, _⟩
  cases h.symm.trans hp

example {D : TypeModel} {Q} (u : Projection f Q D) : u.field.slot.val ≠ 1 := by
  rw [u.position]
  decide

private def atZero : Width f.sig := ⟨fun _ => 0, fun _ h => nomatch h⟩

/-- The pin accepts a width-two RHS annotation. The written field
header has no such restriction, and at zero even the types disagree. -/
example : ¬(∀ ν : Width f.sig, (project.branch ν).arg project.field.slot =
    Numeric.Vector.vec .bool 2) := by
  intro h
  exact (by decide +kernel : (project.branch atZero).arg project.field.slot ≠ Numeric.Vector.vec .bool 2) (h atZero)

/-- Agreement of a separately supplied token with one concrete
allocation discharges the *parsed* selector equation. -/
private theorem field_means (I : Basis P.types) (A : Valuation P.types g) (alloc : I.external.records = some P)
    (eq : ∀ ν : Width f.sig, I.external.tokens "Backend.first" ⟨_, f.sig.scheme.body.erase ν.val⟩ =
      project.value typed ν) : field.Means I A A := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun {_} {x} {_} _ => (Qualified.noSlot x).elim⟩, P, alloc, project, typed, ?_⟩
  funext ν δ
  exact (congrFun (eq ν).symm δ).trans
    (quotation_denote (ns := s.visible) (ls := []) (.head _) ν Fin.elim0 I.inputs A δ (fun i => i.elim0)).symm

end
end Record

run_elab do
  for n in [``Selector.visible, ``quotation_denote, ``family_of_curry, ``family_stable, ``Projection.on_build,
      ``implementation, ``implements_iff, ``sound, ``Function.live_equation, ``Function.fresh_means, ``Record.field_means] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Tests
