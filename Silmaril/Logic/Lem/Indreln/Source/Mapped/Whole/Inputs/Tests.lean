module

import all Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Tests
import all Silmaril.Logic.Lem.Development.Examples.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Thms
meta import Lean.Util.CollectAxioms

/-! # Equal least predicates can have different witness checkers -/

namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Tests
open Core Development
open Elaboration (World)
open scoped Shallow
set_option maxRecDepth 65536

private def sources := lem_files% ["guarded.lem" => "
import List
import A
indreln [R : bool -> bool witness type W; check verify;]
seed : forall. true ==> R true
and
repeat : forall. A.input false && List.all (fun b -> b) (List.map (fun x -> R x) [true;true]) ==> R true
and
vary : forall. A.input true && List.all (fun b -> b) (List.map (fun x -> R x) [A.input false]) ==> R true"]

open Development.Examples.Open (input)
private def extendBase (a : World) := a.batch input.names (Development.Examples.Open.table true) input.abstractModel

private def old (a : World) (b : Bool) : @Model (extendBase a).types (extendBase a).frag :=
  @Model.sum a.types _ _ a.runtime (Development.Examples.Open.table b)

noncomputable section

private structure Fixture where
  world : World
  scope : Elaboration.Scope
  rs : List Surface.Relation
  cs : List Surface.Rule
  group : Scoped world scope rs cs
  model : Bool → @Model world.types world.frag
  designated : model true = world.runtime
  operations : ∀ b, Operations (s := scope) (model b) group.lib
  codecs : group.Codecs
  advertised : group.Advertised

private theorem unchanged (a : World) (b : Bool) {n} {ty : Ty (n+1)}
    (x : (extendBase a).frag.Const ⟨_, ty⟩) : old a b _ x = (extendBase a).runtime _ x := by
  cases x with
  | inl x => rfl
  | inr x => cases x

-- A.input is the open Boolean primitive of Development.Examples.
-- Its two possible values are constant true and identity.
private def setup? : Option Fixture := do
  let some p := (Standard.prepare .hol (Coverage.Tests.imports ++
    [lem_ast% "a.lem" "val input : bool -> bool"] ++ sources.val) (some Standard.fullPredicates)).toOption | none
  let some lib := (Elaboration.linkFilesWith _ _ p.adapter.hooks Coverage.Tests.imports).toOption | none
  let w := extendBase lib.world
  let [f] := sources.val | none
  let env := Elaboration.Namespace.table ["A"] [("input", ["A", "input"])] [] {}
  let reg := ("A", {exports := env, requires := []}) :: lib.exports
  let scope := Elaboration.fileScope reg w f "Guarded"
  let some lay := (Elaboration.layoutWith p.adapter.hooks.plan .hol (Elaboration.origin f) 100 scope f.decls).toOption | none
  let [.install ns ⟨span, .relations _ rs cs⟩ _] := lay.val.2 | none
  let some u := (withHints w ns (fun _ _ _ _ _ _ _ _ _ => none)
    (fun _ => some ⟨default, .app ⟨⟨default, "bool"⟩, []⟩ []⟩) span rs cs).toOption | none
  let h : p.types = w.types := lib.files.extension.types_eq.symm
  let some r := p.results? | none
  let some C := u.codecs? p.layouts (cast (congrArg (p.layouts.Realizes p.witnessFields) h) p.witnesses)
    (cast (congrArg Adapter.Results h) r) | none
  if ok : ns.visible.values.lookup "&&" = none ∧ u.Advertised then
    have on : lib.world.rules.isSome := by rw [lib.files.extension.rules_eq]; rfl
    have ops (b) : Operations (s := ns) (old lib.world b) u.lib :=
      ⟨lib.world.dataLaw on, lib.world.listsLaw on, unchanged _ _ _, unchanged _ _ _,
        fun _ bad => (nomatch ok.1.symm.trans bad)⟩
    return ⟨w, ns, rs, cs, u, old lib.world, rfl, ops, C, ok.2⟩
  else none

namespace Fixture
variable (e : Fixture)

abbrev Slot := Generation.Slot e.group.block
abbrev F := Fact e.world.types e.group.sig Fin.elim0
abbrev r (k : e.Slot) := Generation.clause e.group.block k
def env (k : e.Slot) : @Env 0 _ e.world.types Fin.elim0 (e.r k).locals.types :=
  letI := e.world.types
  fun j => (((e.r k).locals.types j).denote Fin.elim0).point

def out (b : Bool) (k : e.Slot) : e.F := (e.r k).head.fact (e.model b) Fin.elim0 (e.env k)

def Shape : Prop := e.rs.length = 1 ∧ e.group.block.rules.length = 3 ∧
  (∀ i, (e.group.sig i).arity = 1 ∧ (e.rs.get i).check.isSome ∧ ∀ j, (e.group.sig i).types j = .bool) ∧
  ∀ k, (e.r k).locals.arity = 0 ∧ (Generation.calls (e.r k).premise).length = 0

instance : Decidable e.Shape := by unfold Shape; infer_instance

variable (h : e.Shape)

def slot (k : Fin 3) : e.Slot := k.cast h.2.1.symm
def first (i : Fin e.rs.length) : Fin (e.group.sig i).arity := (0 : Fin 1).cast (h.2.2.1 i).1.symm
def obs (x : e.F) : Bool :=
  letI := e.world.types
  cast (congrArg (Val Fin.elim0) ((h.2.2.1 x.1).2.2 _)) (x.2 (e.first h x.1))

def Observed : Prop := ∀ b k,
  e.obs h (e.out b k) = true ∧ Generation.guards (e.model b) Fin.elim0 (e.env k) (e.r k).premise = (k.val != 1 || b) ∧
  (demands (e.model b) e.group k (e.env k)).map (e.obs h) = if k.val = 0 then [] else if k.val = 1 then [true, true] else [b]

instance : Decidable (e.Observed h) := by unfold Observed; infer_instance

theorem injective : Function.Injective (e.obs h) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ eq
  have ij : i = j := Fin.ext (by have := h.1; omega)
  subst j
  apply congrArg (Sigma.mk i)
  funext k
  have ak := (h.2.2.1 i).1
  have idx : k = e.first h i := Fin.ext (by omega)
  subst k
  exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq eq).trans (cast_heq _ _)))

def v (k : e.Slot) : Generation.Witness e.world.types Fin.elim0 e.group.block (e.r k).head.rel :=
  .node k (e.env k) (fun j => (j.cast (h.2.2.2 k).2).elim0)

@[instance_reducible] def eqs : Generation.EqualArgs e.world.types e.group.sig Fin.elim0 :=
  Adapter.Full.eqArgs (Standard.fullPredicates e.world.types) e.group.sig _ Fin.elim0

def works (b : Bool) (k : e.Slot) : Prop :=
  Certifies (e.model b) e.group e.eqs (e.v h k) (e.out b k).2

def FrozenFails : Prop :=
  let P := e.group.package (Standard.fullPredicates _) e.codecs e.advertised
  let N := join ⟨e.world.types, e.model false⟩ P.reference
  N ∈ (freshReference P).admitted ∧ N ∉ (primitives (specification e.group e.eqs e.codecs)).admitted

variable (o : e.Observed h)
include o

theorem works_iff (b : Bool) (k : e.Slot) :
    e.works h b k ↔ (k.val != 1 || b) = true ∧
      ∀ x ∈ demands (e.model b) e.group k (e.env k), x.holds (facts (e.model b) e.group) := by
  unfold works v
  refine (node_iff _ _ _ (e.operations b) k _ _ _).trans ?_
  rw [← (o b k).2.1]
  exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h' => ⟨h'.1, fun j => (j.cast (h.2.2.2 k).2).elim0, h'.2, rfl⟩⟩

theorem membership (b : Bool) (x : e.F) :
    x.holds (facts (e.model b) e.group) ↔ e.obs h x = true := by
  constructor
  · rw [facts_eq _ _ (e.operations b)]
    intro hx
    apply hx (fun j => {ys | e.obs h ⟨j, ys⟩ = true})
    intro k ρ _ _
    have he : ρ = e.env k := funext fun j => (j.cast (h.2.2.2 k).1).elim0
    subst ρ
    exact (o b k).1
  · intro yes
    let k := e.slot h 0
    have eq := e.injective h (yes.trans (o b k).1.symm)
    rw [eq]
    have empty : demands (e.model b) e.group k (e.env k) = [] :=
      List.map_eq_nil_iff.mp ((o b k).2.2.trans (by rfl))
    have ok := (e.works_iff h o b k).mpr ⟨by rfl, by simp [empty]⟩
    exact (complete _ _ _ (e.operations b) _).mpr ⟨e.v h k, ok⟩

theorem guarded (b : Bool) (k : Fin 3) :
    e.works h b (e.slot h k) ↔ k.val = 0 ∨ b = true := by
  rw [e.works_iff h o]
  simp only [e.membership h o]
  rw [← List.forall_mem_map (P := fun x => x = true), (o b _).2.2]
  rcases k with ⟨_ | _ | _ | k, hk⟩ <;> simp [slot]

theorem same : facts (e.model false) e.group = facts (e.model true) e.group := by
  funext i
  exact Set.ext fun xs => (e.membership h o false ⟨i, xs⟩).trans (e.membership h o true ⟨i, xs⟩).symm

theorem changed : e.FrozenFails := by
  refine ⟨(admitted_primitives _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨⟨_, _, ok⟩, _⟩
  change Matches (e.model false) e.group e.eqs e.codecs (e.group.model (Standard.fullPredicates _) e.codecs) at ok
  have ref : table (e.model true) e.group e.eqs e.codecs = e.group.model (Standard.fullPredicates _) e.codecs := by
    rw [e.designated]; exact runtime_table e.group e.codecs (Standard.fullPredicates _)
  rw [← ref] at ok
  have st := (matches_iff _ _ _ _ _ _ (correctness _ _ _ _ (e.operations true))).mp ok
  let k := e.slot h 1
  have yes := (e.guarded h o true 1).mpr (.inr rfl)
  have eq := e.injective h ((o true k).1.trans (o false k).1.symm)
  have vals : (e.out true k).2 = (e.out false k).2 := eq_of_heq (Sigma.mk.inj eq).2
  have hc := (h.2.2.1 (e.r k).head.rel).2.1
  have bad := (st.2 _ hc (e.v h k) _).mpr yes
  rw [vals] at bad
  have no := (e.guarded h o false 1).mp bad
  cases no <;> contradiction

end Fixture

private def observed? : Option {e : Fixture // ∃ h : e.Shape, e.Observed h} := do
  let e ← setup?
  if h : e.Shape then
    if ok : e.Observed h then some ⟨e, h, ok⟩ else none
  else none

private def tested := observed?.get (by lem_rfl)

-- One seed proves R true in both models. Turning off the guard
-- invalidates repeat. The guard in vary stays on, but R false is absent.
private theorem separation :
    let e := tested.val
    ∃ h : e.Shape, (∀ b k, e.works h b (e.slot h k) ↔ k.val = 0 ∨ b = true) ∧
      facts (e.model false) e.group = facts (e.model true) e.group ∧ e.FrozenFails := by
  obtain ⟨h, o⟩ := tested.property
  exact ⟨h, tested.val.guarded h o, tested.val.same h o, tested.val.changed h o⟩

run_elab do
  for n in [``least, ``node_iff, ``complete, ``checker_iff, ``runtime_table, ``expansion, ``same_of_evaluation,
      ``issued, ``opaque_keys, ``frozen_iff, ``fresh_iff, ``pinned_iff, ``nested_union, ``combined, ``site_admitted, ``separation] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end
end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Tests
