module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

/-! # Mapped inductive groups with variable preceding terms

The nominal carriers, symbol resolutions and witness codecs stay fixed.
Evaluate the same written operands in the candidate's preceding model.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs
open Core Development
open Elaboration (World Scope Extension)
open Reconstruction.Expression (Handler Installed)

variable {w : World} {m : Nat} {σ : Signature 0 m} {c : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}
  (M : @Model w.types w.frag)

/-- Use the actual two scoped symbols, including their type instances.
The children supply the list and one projection for each argument. -/
def traversal (X : Fact w.types σ Fin.elim0 → Bool) :
    Handler (Traversal c) (@Reconstruction.Expression.Site.Value [] w.types Fin.elim0)
  | _, _, _, .rows L u, vs, ρ =>
    letI := w.types
    let row := u.elem.denote Fin.elim0
    let bool := (Ty.bool : Ty 0).denote Fin.elim0
    let δ : TyEnv 2 := fun j => if j.val = 0 then row else bool
    let map : (row.carrier → Bool) → List row.carrier → List Bool := M _ L.map.val.sym δ
    M _ L.all.val.sym (fun _ => bool) id
      (map (fun y => X ⟨u.rel, fun j => vs j.succ ρ y⟩) (vs 0 ρ))

def interpret (h : Mapped.Meaning c) (X : Fact w.types σ Fin.elim0 → Bool) :
    Handler (forms c) (@Reconstruction.Expression.Site.Value [] w.types Fin.elim0) :=
  letI := w.types
  Handler.sum (Syntax.interpret (c := c) (T := w.types) Fin.elim0 h X) (traversal (c := c) M X)

/-- Extra certificate obligations from the emitted Core row list and
projections. Direct calls and guards stay in the original block. -/
def rows (ρ : @Env 0 _ w.types Fin.elim0 Γ) : {e : Surface.ExprNode} → Body c ls Γ e → List (Fact w.types σ Fin.elim0)
  | _, .ordinary .. => []
  | _, .each u => letI := w.types; u.children (fun j => (u.operandsAt j).eval M Fin.elim0) ρ
  | _, .both _ _ a b => rows ρ a ++ rows ρ b
  | _, .paren a | _, .block a => rows ρ a

variable {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Scoped w s rs cs)

/-- Only the structural primitives have prescribed values. In
particular no law here fixes imported guard predicates. -/
structure Operations (L : Library w s.visible) : Prop where
  data : @Model.reduct w.types _ _ w.data M = @Data.model w.types
  lists : @Model.reduct w.types _ _ w.lists M = @Lists.model w.types
  map : M _ L.map.val.sym = w.runtime _ L.map.val.sym
  all : M _ L.all.val.sym = w.runtime _ L.all.val.sym
  conj : ∀ (x : w.frag.Const ⟨0, .arr .bool (.arr .bool .bool)⟩),
    s.visible.values.lookup "&&" = some ["Bool", "&&"] → w.lookup ["Bool", "&&"] = some ⟨_, x⟩ →
    (∀ a b, w.runtime _ x Fin.elim0 a b = (a && b)) → ∀ a b, M _ x Fin.elim0 a b = (a && b)

def demands : Generation.Mapped.Demands w.types Fin.elim0 g.block :=
  fun k => (g.clause_eq k).symm ▸ (fun ρ => rows M ρ (g.clauses (g.index k)).body)

/-- Closure on the chosen source trees. The candidate family supplies
only current members. An earlier predicate is evaluated in M. -/
def Closed (h : Mapped.Meaning g.ctx) (X : Relations w.types g.sig Fin.elim0) : Prop :=
  letI := w.types
  ∀ k ρ, ((g.clauses k).body.tree g.lib).denote M Fin.elim0 (interpret (c := g.ctx) M h (truth X)) ρ = true →
    ((g.clauses k).conclusion.fact M Fin.elim0 h ρ).holds X

def facts : Relations w.types g.sig Fin.elim0 :=
  letI := w.types
  fun i => {xs | ∀ X, Closed M g (Installed.interpret (ps := []) (ns := s.visible) M Fin.elim0) X → xs ∈ X i}

variable (eqs : Generation.EqualArgs w.types g.sig Fin.elim0) (C : g.Codecs)

/-- Complete evidence for one particular original witness. Recompute
guards and the variable number of mapped children from this input. -/
def Certifies {i} (v : Generation.Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) : Prop :=
  ∃ a, Generation.Mapped.forget (demands M g) a = v ∧ Generation.Mapped.verify M (demands M g) eqs a = some xs

/-- Specify every checker output, even a value not in the image of the
tuple encoding. The predicate uses source leastness, independently of
the witness representation. -/
structure Matches (Y : @Model w.types g.fragment) : Prop where
  predicate : ∀ i, Y _ (.rel i) Fin.elim0 = characteristic (facts M g) i
  constructor : ∀ k hw, Y _ (.ctor k hw) Fin.elim0 = g.make C k hw
  checker : ∀ i hc v b,
    (C.results.maybeAt Fin.elim0 _).symm (Y _ (.check i hc) Fin.elim0 (C.wit i (g.deps.1 i hc) v)) = some b ↔
      ∃ xs, Certifies M g eqs v xs ∧ Adapter.bundle C.results Fin.elim0 (g.sig i).types xs = b

/-- Mathematical implementation. The checker tests missing children
against the *new* least family. -/
noncomputable def check {i} (v : Generation.Witness w.types Fin.elim0 g.block i) :=
  Generation.Mapped.check M (demands M g) eqs (truth (Generation.Mapped.denotes M (demands M g))) v

noncomputable def table : @Model w.types g.fragment
  | _, .rel i, δ => (Subsingleton.elim Fin.elim0 δ) ▸ characteristic (Generation.Mapped.denotes M (demands M g)) i
  | _, .ctor k hw, δ => (Subsingleton.elim Fin.elim0 δ) ▸ g.make C k hw
  | _, .check i hc, δ =>
    letI := w.types
    let fn : Val Fin.elim0 (g.checkerType i) := fun a =>
      C.results.maybeAt Fin.elim0 _ ((check M g eqs ((C.wit i (g.deps.1 i hc)).symm a)).map
        (Adapter.bundle C.results Fin.elim0 (g.sig i).types))
    (Subsingleton.elim Fin.elim0 δ) ▸ fn

def specification : PrimitiveRelation w.frag g.fragment :=
  fun old Y => ∃ h : old.types = w.types,
    Operations (s := s) (h ▸ old.terms) g.lib ∧ Matches (h ▸ old.terms) g eqs C (h ▸ Y)

/-- Agreement of the observable parts of the new table. The codecs
are fixed, and we compare evidence only where a checker was requested. -/
def SameResults (N : @Model w.types w.frag) : Prop :=
  facts M g = facts N g ∧
    ∀ j : Fin rs.length, (rs.get j).check.isSome → ∀ (v : Generation.Witness w.types Fin.elim0 g.block j) xs,
      Certifies M g eqs v xs ↔ Certifies N g eqs v xs

variable {v : World} {t : Surface.Target} {level : String → Nat} {f : Extension w v}
  {p : Elaboration.Publication} {ts : Surface.Targets}

def realizes (a : Site t level f s ts rs cs p) (N : Interpretation v.frag) : Prop :=
  N.reduct a.embed ∈ (primitives (specification a.group (a.full.eqArgs a.group.sig _ Fin.elim0) a.codecs)).admitted

def meaning (t : Surface.Target) (level : String → Nat) : Standard.Denotation.Whole.Meaning (contract t level) :=
  fun {_ _ f s d p} x N => law t level x ∧
    ∀ ts rs cs (src : d.val = .relations ts rs cs) (u : Site t level f s ts rs cs p),
      x = u.installation src → realizes u N

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs
