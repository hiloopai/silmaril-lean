module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Check
public import Silmaril.Logic.Lem.Directives.Family.Priority.Resolver
public import Silmaril.Logic.Lem.Directives.Family.Thms
public import Silmaril.Logic.Lem.Pattern.Thms
import Silmaril.Logic.Lem.Standard.Denotation.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Family.Priority.Selection
import Silmaril.Proofs.Logic.Lem.Directives.Family.Priority.Branches

/-! # Priority, lexical provenance and semantics of the selected match -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority
open Core Elaboration
open CrossTarget.Scheduled (Site sites)

variable {ns names ty pats z} (col : Column ns names ty pats) (t : Surface.Target) (hist : List (Site z))

theorem Column.request_origin {r} (mem : r ∈ col.requests) :
    Linker.Address ns .function r.path r.key ∧ (r.path.rest = [] → r.path.root.val ∉ names) ∧
    ∃ s args, (⟨s, .app r.path args⟩ : Surface.Pattern) ∈ pats ∧ args.length = r.arity :=
  Proofs.heads_origin col.heads mem

theorem latest_iff (a : Site z) :
    latest col t hist = some a ↔
    (status col t a = .eligible ∨ status col t a = .unresolved) ∧
      ∃ newer older, hist.reverse = newer ++ a :: older ∧
        ∀ b ∈ newer, status col t b = .other ∨ status col t b = .incomplete :=
  Proofs.latest_iff col t hist a

theorem latest_append (more : List (Site z)) :
    latest col t (hist ++ more) = (latest col t more).or (latest col t hist) := by
  simp only [latest, List.reverse_append, List.find?_append]

theorem default_iff : choose col t hist = .ok none ↔ ∀ a ∈ hist, status col t a = .other :=
  Proofs.default_iff col t hist

theorem winner_iff : (∃ a, choose col t hist = .ok (some a)) ↔ Nonempty (Winner col t hist) :=
  Proofs.winner_iff col t hist

theorem recognized_iff : recognized col t hist ↔ Recognized col t hist :=
  Proofs.recognized_iff col t hist

theorem chooseAt_iff (later : List (Site z)) (v : Option (Winner col t (hist ++ later))) :
    chooseAt col t hist later = .ok v ↔ Recognized col t hist ∧ choose col t (hist ++ later) = .ok v := by
  rw [← recognized_iff]
  unfold chooseAt
  split <;> simp_all [reject]

/-- Every selected pattern family of the input occurs in the searched history. -/
theorem considered {reg w fs t} (b : Build t reg w fs) {owner ts ex id xs cs op}
    (src : InSources fs owner (.directive (.patternMatch ts ex id xs cs op))) (on : selected t ts) :
    ∃ a ∈ sites b.files, a.scope.path = owner ∧ a.decl.val = .directive (.patternMatch ts ex id xs cs op) := by
  obtain ⟨_, _, _, eq, _, job⟩ := b.adaptedJob src on rfl
  obtain ⟨_, _, a, ha, h⟩ := Standard.Denotation.installation b job
  exact ⟨a, ha, (congrArg Scope.path (Job.install.inj h).1).trans eq, congrArg (·.val) (Job.install.inj h).2.1⟩

open Pattern in
theorem rows_iff {n k F} {D : TypeModel} {O : @Observations D} {M : Model F} {l : Locals n} {r : Ty n}
    (L : Layout n k) {δ : TyEnv n} {ρ : Env δ l.ctx}
    {make : L.Payload (D := D) δ → Val δ L.carrier} {B : L.Branches (D := D) δ r}
    {A : Layout.Default L.exhaustive (Val δ r)} {cs : List (Clause M l L.carrier r)}
    (rows : L.RowsAt δ ρ make B A cs) (sep : L.Separates δ make) (x : Val δ L.carrier) (y : Val δ r) :
    L.Result δ make x B A y ↔ ∃ i, First δ ρ x cs i y :=
  Proofs.rows_iff L rows sep x y

namespace Winner
variable {col t hist} (a : Winner col t hist)

include a in
theorem recognized : Recognized col t hist := by
  intro r h
  exact .inr ⟨a.site, List.mem_reverse.mp (List.mem_of_find?_eq_some a.first),
    a.checked, a.exactCheck, a.subject, a.members (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

theorem unique_site (b : Winner col t hist) : a.site = b.site :=
  Option.some.inj (a.first.symm.trans b.first)

theorem origin {reg w fs} (b : Build t reg w fs) (win : Winner col t (sites b.files)) :
    InSources fs win.site.scope.path win.site.decl.val ∧ active t win.site.decl.val :=
  scheduled b (List.mem_reverse.mp (List.mem_of_find?_eq_some win.first))

open Pattern
section
variable {n : Nat} (σ : Fin a.checked.params.length → Ty n) {r : Ty n} {l : Locals n}
  {path} (has : a.checked.casePath = some path)
  (u : Term z.frag l.ctx (a.layout σ).carrier)
  {bs : ∀ i, Term z.frag l.ctx ((a.layout σ).branch r i)}
  {alt : Layout.Default a.checked.exhaustive (Term z.frag l.ctx r)}
  {D : TypeModel} {O : @Observations D} {M : Model z.frag}
  {cs : List (Clause M l (a.layout σ).carrier r)}

theorem covers (sep : ∀ δ, (a.layout σ).Separates δ (a.checked.make σ (M.reduct a.site.through.hom) δ))
    (rows : a.Branches σ bs alt cs) : Covers cs := by
  intro δ ρ x
  obtain ⟨y, hy, _⟩ := (a.layout σ).unique_result δ _ (sep δ) x
    (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ)
  exact ((rows_iff (a.layout σ) (rows δ ρ) (sep δ) x y).mp hy).imp fun _ hi => ⟨y, hi⟩

theorem first_iff (rows : a.Branches σ bs alt cs) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (ok : a.checked.Realizes σ (M.reduct a.site.through.hom) δ r) (y : Val δ r) :
    (a.call σ has u bs alt).eval M δ ρ = y ↔ ∃ i, First δ ρ (u.eval M δ ρ) cs i y :=
  (a.checked.case_iff σ has a.site.through.hom u bs alt M δ ρ ok y).trans
    (rows_iff (a.layout σ) (rows δ ρ) ok.1 _ y)

/-- The ordinary decision tree and the selected case split compute
the same value. No condition on the compiler's fallback is needed. -/
theorem compile_eq (ops : Includes M Data.model) (fallback : Term z.frag l.ctx r)
    (rows : a.Branches σ bs alt cs) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (ok : a.checked.Realizes σ (M.reduct a.site.through.hom) δ r) :
    (Pattern.compile ops u fallback cs).value.eval M δ ρ = (a.call σ has u bs alt).eval M δ ρ := by
  obtain ⟨_, hit⟩ := (a.first_iff σ has u rows δ ρ ok _).mp rfl
  exact (Pattern.compile_hit ops δ ρ u fallback hit).2

universe U V
open Silmaril.Inst (Comorphism)
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

/-- Only the winning family needs a law in this target model. The
candidate must denote the first source row at every assignment. -/
theorem target_iff (E : Development.Target.EquationCompiler c) (X : B.Mod (c.sig z.frag))
    (v : Term z.frag l.ctx r) :
    let N := c.mod _ X
    letI := N.types
    ∀ {_O : Observations} {cs : List (Clause N.terms l (a.layout σ).carrier r)},
    (∀ δ, a.checked.Realizes σ (N.terms.reduct a.site.through.hom) δ r) →
    a.Branches σ bs alt cs →
    ((B.I.obj (c.sig z.frag)).Sat X (E.emit (a.call σ has u bs alt) v) ↔
      ∀ δ ρ, ∃ i, First δ ρ (u.eval N.terms δ ρ) cs i (v.eval N.terms δ ρ)) := by
  intro N O cs ok branches
  refine (a.checked.target_iff σ has a.site.through.hom u bs alt E X v ok).trans ?_
  exact forall_congr' fun δ => forall_congr' fun ρ => rows_iff (a.layout σ) (branches δ ρ) (ok δ).1 _ _

/-- Transport an independently checked row compiler and the winning
call together. The larger model must restrict to the same table. -/
theorem agree_after {G : Fragment} (f : Hom z.frag G)
    (E : Development.Target.EquationCompiler c) (X : B.Mod (c.sig G))
    (table : (c.mod G X).reduct f = ⟨D, M⟩)
    (ops : Includes M Data.model) (fallback : Term z.frag l.ctx r)
    (rows : a.Branches σ bs alt cs)
    (ok : ∀ δ, a.checked.Realizes σ (M.reduct a.site.through.hom) δ r) :
    (B.I.obj (c.sig G)).Sat X (E.emit ((Pattern.compile ops u fallback cs).value.map f)
      ((a.call σ has u bs alt).map f)) := by
  rw [E.sat, Lem.ToHOL.equation_map]
  refine (Lem.ToHOL.family.plain.sat_map f _ _).mpr (show Lem.ToHOL.family.holds ((c.mod G X).reduct f) _ from table.symm ▸ ?_)
  exact (Lem.ToHOL.equation_holds_iff _ _ _).mpr fun δ ρ => a.compile_eq σ has u ops fallback rows δ ρ (ok δ)

end

/-- Discharge the linker's existing rule for the exact located input
and arms in the world **after** this history. Each RHS is checked
in the context of its own pattern, using the winning constructor
views at these locations only. -/
@[expose] def step {ps : List String} {ls : Locals ps.length} {input : Surface.Expr} {rows : Pattern.Expression.Rows}
    {query : Column ns (ls.map Prod.fst) ty (rows.map Prod.fst)} (win : Winner query t hist)
    (τ : Fin win.checked.params.length → Ty ps.length) {p} (elim : win.checked.casePath = some p)
    {out : Ty ps.length} (arg : Term z.frag ls.ctx (win.layout τ).carrier)
    {branches : ∀ i, Term z.frag ls.ctx ((win.layout τ).branch out i)}
    {miss : Layout.Default win.checked.exhaustive (Term z.frag ls.ctx out)}
    {obs : @Observations z.types} {base : @Pattern.Resolver z.types obs _ z.runtime ps.length}
    {tests : letI := z.types; ∀ δ, win.checked.Realizes τ (z.runtime.reduct win.site.through.hom) δ .bool}
    {fields : letI := z.types; ∀ i δ,
      win.checked.Realizes τ (z.runtime.reduct win.site.through.hom) δ (win.checked.payloadType τ i)}
    {unused : ∀ i, Op z.frag (win.layout τ).carrier (win.checked.payloadType τ i)}
    {clauses : letI := z.types; List (Clause z.runtime ls (win.layout τ).carrier out)}
    (align : Pattern.Linker.Aligned (win.resolver τ elim base tests fields unused) rows clauses)
    (arity : TupleArity.Consistent rows.arities)
    (children : ∀ c ∈ Pattern.Linker.child ls input arg :: Pattern.Linker.bodies rows clauses, Pattern.Linker.Justified z ns c)
    (ok : letI := z.types; ∀ δ, win.checked.Realizes τ (z.runtime.reduct win.site.through.hom) δ out)
    (order : win.Branches τ branches miss clauses) :
    Pattern.Linker.ResultStep (win.resolver τ elim base tests fields unused) ns ls (.cases (some input) rows) :=
  ⟨out, win.call τ elim arg branches miss, _,
    .input arg clauses _ (.cases input rows) align (win.covers τ (fun δ => (ok δ).1) order)
      (fun δ ρ => (win.first_iff τ elim arg order δ ρ (ok δ) _).mp rfl) arity, children⟩

end Winner
end Silmaril.Logic.Lem.Directives.Family.Priority
