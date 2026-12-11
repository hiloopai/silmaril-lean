module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Installation

/-! # Input laws for mapped relation predicates, constructors and checkers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs
open Core Development
open Elaboration (World Scope Extension Entry)
open Standard.Denotation.Whole (inputLaw ReferenceAt withInputLaw)

section
variable {w : World} {m : Nat} {σ : Signature 0 m} {c : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}
  (M : @Model w.types w.frag) (L : Library w c.visible)

/-- The list and its projections use the candidate's preceding interpretation.
Repeated rows are preserved. -/
theorem traversal_eq (map : M _ L.map.val.sym = w.runtime _ L.map.val.sym)
    (all : M _ L.all.val.sym = w.runtime _ L.all.val.sym)
    (X : Fact w.types σ Fin.elim0 → Bool) (u : Each c ls Γ e)
    (vs : ∀ j, @Reconstruction.Expression.Site.Value [] w.types Fin.elim0 (u.sites j))
    (ρ : @Env 0 _ w.types Fin.elim0 Γ) :
    traversal (c := c) M X (.rows L u) vs ρ = (u.children vs ρ).all X :=
  Proofs.traversal_eq M L map all X u vs ρ

/-- Specialization at the designated runtime before assembling a block. -/
theorem runtime_rows (p : Body c ls Γ e) (ρ : @Env 0 _ w.types Fin.elim0 Γ) :
    rows w.runtime ρ p = p.demands ρ := Proofs.runtimeRows p ρ

theorem split (map : M _ L.map.val.sym = w.runtime _ L.map.val.sym)
    (all : M _ L.all.val.sym = w.runtime _ L.all.val.sym)
    {h : Mapped.Meaning c} (law : Syntax.Laws (c := c) M Fin.elim0 h)
    (p : Body c ls Γ e) (X : Relations w.types σ Fin.elim0) (ρ : @Env 0 _ w.types Fin.elim0 Γ) :
    letI := w.types
    (p.tree L).denote M Fin.elim0 (interpret (c := c) M h (truth X)) ρ = true ↔
      p.direct.holds M Fin.elim0 X ρ ∧ ∀ x ∈ rows M ρ p, x.holds X :=
  Proofs.split M L map all law p X ρ

variable {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Scoped w s rs cs)

/-- Split conjunctions use the Boolean connective. If resolved as an
import, the same operands give the same result at that symbol. -/
theorem conjunction (ops : Operations (s := s) M g.lib) (ok : Conjunction w s.visible) :
    s.visible.values.lookup "&&" = none ∨ ∃ x : w.frag.Const ⟨0, .arr .bool (.arr .bool .bool)⟩,
      s.visible.values.lookup "&&" = some ["Bool", "&&"] ∧ w.lookup ["Bool", "&&"] = some ⟨_, x⟩ ∧
      ∀ a b, M _ x Fin.elim0 a b = (a && b) := by
  cases ok with
  | «syntax» h => exact .inl h
  | imported x sc key eq => exact .inr ⟨x, sc, key, ops.conj x sc key eq⟩

theorem runtime_demands : demands w.runtime g = g.demands :=
  Proofs.runtime_demands g

theorem closed_iff (ops : Operations (s := s) M g.lib) {h : Mapped.Meaning g.ctx}
    (law : Syntax.Laws (c := g.ctx) M Fin.elim0 h) (X : Relations w.types g.sig Fin.elim0) :
    Closed M g h X ↔ Generation.Mapped.Closed M (demands M g) X :=
  Proofs.closed_iff M g ops law X

theorem facts_eq (ops : Operations (s := s) M g.lib) :
    facts M g = Generation.Mapped.denotes M (demands M g) :=
  Proofs.facts_eq M g ops

/-- Leastness on the exact, typed source clauses. -/
theorem least (ops : Operations (s := s) M g.lib) {h : Mapped.Meaning g.ctx}
    (law : Syntax.Laws (c := g.ctx) M Fin.elim0 h) : IsLeast {X | Closed M g h X} (facts M g) := by
  rw [facts_eq M g ops]
  simp_rw [closed_iff M g ops law]
  exact Generation.Mapped.least M (demands M g)

variable (eqs : Generation.EqualArgs w.types g.sig Fin.elim0) (C : g.Codecs) {i : Fin rs.length}

theorem check_iff (v : Generation.Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) :
    check M g eqs v = some xs ↔ Certifies M g eqs v xs :=
  Proofs.check_iff M g eqs v xs

/-- Direct subwitnesses must check on the exact operands. Every
mapped row must hold in the new least family even if all guards pass. -/
theorem node_iff (ops : Operations (s := s) M g.lib)
    (k : Generation.Slot g.block) (ρ : @Env 0 _ w.types Fin.elim0 (Generation.clause g.block k).locals.types)
    (sub : ∀ j, Generation.Witness w.types Fin.elim0 g.block (Generation.child (Generation.clause g.block k) j).rel)
    (xs : Args w.types g.sig Fin.elim0 (Generation.clause g.block k).head.rel) :
    letI := w.types
    letI r := Generation.clause g.block k
    Certifies M g eqs (.node k ρ sub) xs ↔
      Generation.guards M Fin.elim0 ρ r.premise = true ∧
      (∀ j, Certifies M g eqs (sub j) ((Generation.child r j).fact M Fin.elim0 ρ).2) ∧
      (∀ x ∈ demands M g k ρ, x.holds (facts M g)) ∧ (r.head.fact M Fin.elim0 ρ).2 = xs :=
  Proofs.node_iff M g eqs ops k ρ sub xs

theorem complete (ops : Operations (s := s) M g.lib) (xs : Args w.types g.sig Fin.elim0 i) :
    xs ∈ facts M g i ↔ ∃ v, Certifies M g eqs v xs :=
  Proofs.complete M g eqs ops xs

theorem accepts (Y : @Model w.types g.fragment) (ok : Matches M g eqs C Y)
    (xs : Args w.types g.sig Fin.elim0 i) :
    letI := w.types
    Binders.applyPred (g.sig i).types (Y _ (.rel i) Fin.elim0) xs = true ↔ xs ∈ facts M g i :=
  Proofs.accepts M g eqs C Y ok xs

theorem checker_iff (Y : @Model w.types g.fragment) (ok : Matches M g eqs C Y) (hc : (rs.get i).check.isSome)
    (v : Generation.Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) :
    (C.results.maybeAt Fin.elim0 _).symm (Y _ (.check i hc) Fin.elim0 (C.wit i (g.deps.1 i hc) v)) =
      some (Adapter.bundle C.results Fin.elim0 (g.sig i).types xs) ↔ Certifies M g eqs v xs :=
  Proofs.checker_iff M g eqs C Y ok hc v xs

theorem correctness (ops : Operations (s := s) M g.lib) : Matches M g eqs C (table M g eqs C) :=
  Proofs.correctness M g eqs C ops

theorem unique {Y Z : @Model w.types g.fragment} (h : Matches M g eqs C Y) (k : Matches M g eqs C Z) :
    Y = Z :=
  Proofs.unique M g eqs C h k

theorem runtime_table (Q : Adapter.Full w.types) :
    table w.runtime g (Q.eqArgs g.sig _ Fin.elim0) C = g.model Q C :=
  Proofs.runtime_table g C Q

theorem matches_iff (N : @Model w.types w.frag) (Y : @Model w.types g.fragment) (ok : Matches N g eqs C Y) :
    Matches M g eqs C Y ↔ SameResults M g eqs N :=
  Proofs.matches_iff M g eqs C N Y ok

/-- A sufficient test on earlier evaluations alone. No agreement
assumption on the new least predicates or witnesses is needed. -/
theorem same_of_evaluation (N : @Model w.types w.frag)
    (left : Operations (s := s) M g.lib) (right : Operations (s := s) N g.lib)
    (rows : demands M g = demands N g)
    (agree : ∀ k : Generation.Slot g.block, let r := Generation.clause g.block k
      ∀ ρ, Generation.guards M Fin.elim0 ρ r.premise = Generation.guards N Fin.elim0 ρ r.premise ∧
        (r.head.fact M Fin.elim0 ρ).2 = (r.head.fact N Fin.elim0 ρ).2 ∧
        ∀ j, ((Generation.child r j).fact M Fin.elim0 ρ).2 = ((Generation.child r j).fact N Fin.elim0 ρ).2) :
    SameResults M g eqs N :=
  Proofs.same_of_evaluation M g eqs N left right rows agree

/-- Include the equations on imports. Uniqueness concerns the expansion
to this sum of fragments at the given carriers and codecs. -/
theorem unique_table (ops : Operations (s := s) M g.lib) :
    ∃! Y, specification g eqs C ⟨_, M⟩ Y :=
  ⟨_, ⟨rfl, ops, correctness M g eqs C ops⟩,
    fun _ ⟨_, _, h⟩ => unique M g eqs C h (correctness M g eqs C ops)⟩

theorem expansion (ops : Operations (s := s) M g.lib) (B : Development.Contract w.frag) (ok : ⟨_, M⟩ ∈ B.admitted) :
    ∃! N ∈ (B.extend Hom.left (primitives (specification g eqs C))).admitted, N.reduct Hom.left = ⟨_, M⟩ :=
  primitives_unique B (specification g eqs C) _ ok (unique_table M g eqs C ops)
end

variable {w v : World} {f : Extension w v} {t level s ts rs cs p}
  (u : Site t level f s ts rs cs p)

theorem installed : Matches u.world.runtime u.group (u.full.eqArgs u.group.sig _ Fin.elim0) u.codecs
    (u.group.model u.full u.codecs) := Proofs.installed u

theorem designated : realizes u (runtime v) := Proofs.designated u

/-- The actual mapped installer introduces a primitive batch with no
saved equations. This is stronger than its declaration policy. -/
theorem issued {r span} (incl : (policy t level).Included r) (on : w.rules = some r)
    (hook : Elaboration.GroupExpressionHook w) (supply : Supply w.types) (hints : Surface.Rule → Option Surface.Ty)
    (a : Elaboration.Installation w s ⟨span, .relations ts rs cs⟩ p)
    (ok : Mapped.install incl on s ⟨span, .relations ts rs cs⟩ p hook supply hints = .ok a) :
    installs a.extension = true ∧ Development.Target.hol.equations a.extension = [] :=
  Proofs.issued incl on hook supply hints a ok

theorem opaque_keys (absent : Development.Target.hol.equations f = []) (x : Entry u.group.fragment) :
    v.bodyAt (s.key (u.group.spelling x)) = none :=
  Standard.Denotation.Whole.no_body f (Proofs.fresh u x) (by rw [absent]; simp)

/-- A runtime representation need not be an opaque batch. Check the
actual history before reducing the pinned law to source alignment. -/
theorem pinned_iff {d} (x : Reconstruction.Whole.Installation (contract t level) f s d p) (batch : installs f) :
    inputLaw pinned (meaning t level) x ↔ law t level x := by
  rw [Standard.Denotation.Whole.pinned_input_iff x batch]
  exact ⟨And.left, fun h => ⟨h, fun _ _ _ _ a _ => designated a⟩⟩

/-- Pinning just the fresh keys fixes the table if they have no
saved definitions. Earlier terms remain free. -/
theorem reference {P : InstallPolicy} (ref : ∀ x : Entry u.group.fragment, ReferenceAt P (s.key (u.group.spelling x)))
    (absent : ∀ x : Entry u.group.fragment, v.bodyAt (s.key (u.group.spelling x)) = none)
    (C : Development.Contract w.frag) (N : Interpretation v.frag) (ok : N ∈ (follow P f C).admitted) :
    N.reduct (Hom.right.comp u.embed) = ⟨u.world.types, u.group.model u.full u.codecs⟩ :=
  Proofs.reference u ref absent C N ok

variable (M : @Model u.world.types u.world.frag)

/-- Necessary and sufficient for freezing the runtime table. The
requested checkers observe more than predicate membership. -/
theorem frozen_iff :
    specification u.group (u.full.eqArgs u.group.sig _ Fin.elim0) u.codecs ⟨_, M⟩ (u.group.model u.full u.codecs) ↔
      Operations (s := s) M u.group.lib ∧ SameResults M u.group (u.full.eqArgs u.group.sig _ Fin.elim0) u.world.runtime := by
  have eq := matches_iff M u.group _ _ _ _ (installed u)
  exact ⟨fun ⟨_, ops, h⟩ => ⟨ops, eq.mp h⟩, fun ⟨ops, h⟩ => ⟨rfl, ops, eq.mpr h⟩⟩

theorem fresh_iff (absent : ∀ x : Entry u.group.fragment, v.bodyAt (s.key (u.group.spelling x)) = none)
    (C : Development.Contract w.frag) (N : Interpretation v.frag) (ok : N ∈ (follow freshReference f C).admitted)
    (old : N.reduct (Hom.left.comp u.embed) = ⟨_, M⟩) :
    realizes u N ↔ Operations (s := s) M u.group.lib ∧
      SameResults M u.group (u.full.eqArgs u.group.sig _ Fin.elim0) u.world.runtime := by
  have new := reference u (fun _ => Standard.Denotation.Whole.fresh_at _) absent C N ok
  rw [realizes, Proofs.candidate_eq u N M old new]
  exact (admitted_primitives _ ⟨_, M⟩ _).trans (frozen_iff u M)

/-- Strengthen the existing reader on the same trees. Decline jobs
without a detected nested premise or without a primitive installation. -/
def reader {r} (own : Adapter.OwnsRelations r) (level : String → Nat) :
    Reconstruction.Whole.Reader (withInputLaw (alignment r.target level) (meaning r.target level) pinned)
      (some ((policy r.target level).union r rfl)) where
  expression := (Coverage.reader own level).expression
  install hr j :=
    if h : installs j.extension then
      ((Coverage.reader own level).install hr j).map fun a =>
        ⟨a.down.elim fun x hx => ⟨x, hx, (pinned_iff x h).mpr hx⟩⟩
    else none

theorem reader_accepts {r span} (own : Adapter.OwnsRelations r)
    (hr : w.rules = some ((policy r.target level).union r rfl))
    (j : Elaboration.CheckedInstallation w s ⟨span, .relations ts rs cs⟩ p) :
    ((reader own level).install hr j).isSome = (installs j.extension && hasNested rs cs) := by
  simp only [reader]
  split <;> simp_all [Coverage.reader_accepts]

open Reconstruction

/-- On a detected nested declaration the other contract cannot
authorize any plan. Hence the law for every authorizing component
of the union is equivalent to alignment. -/
theorem nested_union {r span} (on : w.rules = some r) (hit : hasNested rs cs) (batch : installs f)
    (x : Whole.Installation (Whole.Contract.union (contract t level) Source.Coverage.contract)
      f s ⟨span, .relations ts rs cs⟩ p) :
    inputLaw pinned (Standard.Denotation.Whole.Meaning.union (meaning t level) Source.Coverage.Inputs.meaning) x ↔
      Whole.Contract.Law.union (law t level) Source.Coverage.law x :=
  Proofs.nested_union on hit batch x

/-- Outside the detected fragment, retain the side that supplied both
the trees and their input law. This does not assume disjointness. -/
def combined {r} (own : Adapter.OwnsRelations r) (level : String → Nat) :
    Whole.Reader ((withInputLaw (alignment r.target level) (meaning r.target level) pinned).union
      (withInputLaw Source.Coverage.alignment Source.Coverage.Inputs.meaning pinned).install)
      (some ((policy r.target level).union r rfl)) where
  expression := (Coverage.combined own level).expression
  install hr j :=
    if h : installs j.extension then
      ((Coverage.combined own level).install hr j).map fun a =>
        ⟨a.down.elim fun x hx => ⟨x, hx.imp
          (fun ⟨y, eq, ok⟩ => ⟨y, eq, ok, (pinned_iff y h).mpr ok⟩)
          (fun ⟨y, eq, ok⟩ => ⟨y, eq, ok, (Source.Coverage.Inputs.pinned_iff _ y).mpr ok⟩)⟩⟩
    else none

/-- One resolution at this actual site works in every admitted final
model. No coverage hypothesis on the other jobs is needed. -/
theorem site_admitted {r D fs} (own : Adapter.OwnsRelations r)
    (b : Elaboration.DevelopmentWith ((policy r.target level).union r rfl) D fs)
    (a : CrossTarget.Scheduled.Site b.world) (mem : a ∈ CrossTarget.Scheduled.sites b.files)
    (src : a.decl.val = .relations ts rs cs) (hit : hasNested rs cs) (batch : installs a.install.extension) :
    ∃ z : Site r.target level a.install.extension a.scope ts rs cs a.pub,
      ∀ C (N : (Development.linked b pinned C).Model), meaning r.target level (z.installation src) (N.val.reduct a.suffix.hom) := by
  obtain ⟨z⟩ := Proofs.at_job own hit (a.through.rules_eq.symm.trans b.files.extension.rules_eq) a.install src
  exact ⟨z, Standard.Denotation.Whole.site_admitted a mem _ ((pinned_iff _ batch).mpr (z.matched src))⟩

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs
