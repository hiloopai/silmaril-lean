module

public import Silmaril.Logic.Lem.Indreln.Source.Check
public import Silmaril.Logic.Lem.Indreln.Generation.Mode.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Thms
public import Silmaril.Logic.Lem.Indreln.ToHOL.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Link

/-! # Guarantees of the parsed inductive declaration hook -/

public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core
open Elaboration (World Scope Key Entry)
open Generation (conjunctive)

variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length}

theorem AtomLinks.saturated {x xs a} (h : AtomLinks c ls Γ x xs a) :
    Saturated c.names (fun i => (σ i).arity) x xs :=
  Proofs.saturated h

theorem PremiseLinks.positive {e p} (h : PremiseLinks c ls Γ e p) :
    Positive c.names (fun i => (σ i).arity) e ∧ conjunctive p = true :=
  Proofs.positive h

theorem RuleLinks.restricted {types r v} (h : RuleLinks c types r v) :
    LocalScope c (localNames r) ∧ r.name.val = v.name ∧
      Saturated c.names (fun i => (σ i).arity) r.relation.val r.args ∧
      Positive c.names (fun i => (σ i).arity) r.premise.val ∧ conjunctive v.premise = true :=
  Proofs.restricted h

/-- Every annotation, test and argument uses the same source-ordered locals. -/
theorem RuleLinks.scoped {types r v} (h : RuleLinks c types r v) :
    ∃ Γ p a, v = ⟨r.name.val, ⟨(localNames r).length, Γ⟩, p, a⟩ ∧ LocalScope c (localNames r) ∧
      (∀ i t, annotation r i = some t → types.forms ps t.val (Γ i)) ∧
      PremiseLinks c (localNames r) Γ r.premise.val p ∧ AtomLinks c (localNames r) Γ r.relation.val r.args a := by
  cases h with
  | mk Γ hs ht hp ha => exact ⟨Γ, _, _, rfl, hs, ht, hp, ha⟩

theorem RuleLinks.noCalls {types r v} (h : RuleLinks c types r v)
    (ho : Ordinary (List.ofFn c.names) r.premise.val) : Generation.calls v.premise = [] :=
  Proofs.rule_noCalls h ho

namespace Linked

variable (b : Linked E w s rs rules)

theorem all_conjunctive : ∀ r ∈ b.block.rules, conjunctive r.premise = true := by
  intro r hr
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
  exact (b.links k).restricted.2.2.2.2

theorem source_positive (r : Surface.Rule) (hr : r ∈ rules) :
    Saturated (memberNames rs) (fun i => (b.sig i).arity) r.relation.val r.args ∧
      Positive (memberNames rs) (fun i => (b.sig i).arity) r.premise.val := by
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
  have h := (b.links k).restricted
  exact ⟨h.2.2.1, h.2.2.2.1⟩

theorem lookup_rel (i : Fin rs.length) :
    b.lookup (b.key i) = some ⟨_, .inr (Symbol.rel i)⟩ :=
  Proofs.lookup_rel b i

theorem lookup_old {k : Key} {e : Entry w.frag} (h : w.lookup k = some e) :
    b.lookup k = some (Entry.map Hom.left e) :=
  Proofs.lookup_old b h

variable {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)

theorem executableWorld_eq (plan : (T : TypeModel) → (m : @Model T w.frag) →
    Generation.GroundPlan m b.block) : b.executableWorld plan = b.world := by
  unfold executableWorld world
  rw [(plan w.types w.runtime).model_eq]
  congr 1; funext t; exact (plan t w.model).model_eq

theorem reduct_world : (@World.model b.world T).reduct Hom.left = w.model := rfl

theorem world_rel (i : Fin rs.length) :
    @World.model b.world T _ (Sum.inr (Symbol.rel i)) δ =
      characteristic (b.block.denotes w.model δ) i :=
  Compile.extend_rel w.model δ b.block i

/-- For a group with only guards in the source premises, the least
predicate is exactly the union of the enabled ground conclusions. -/
theorem guards_iff (h : GuardsOnly rs rules) (i : Fin rs.length) (xs : Args T b.sig δ i) :
    xs ∈ b.block.denotes M δ i ↔ ∃ k ρ,
      Generation.guards M δ ρ (b.clauses k).premise = true ∧ (b.clauses k).head.fact M δ ρ = ⟨i, xs⟩ :=
  Proofs.guards_iff b M δ h i xs

/-- One implication for every original clause suffices for simultaneous induction. -/
theorem induction {X : Relations T b.sig δ} (h : ∀ k, (b.clauses k).closed M δ X) :
    b.block.denotes M δ ≤ X := by
  apply b.block.induction M δ
  intro r hr
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact h k

variable (eqs : Generation.EqualArgs T b.sig δ) (i : Fin rs.length)

theorem check_iff (xs : Args T b.sig δ i) :
    (∃ v, b.check M eqs i v = some xs) ↔ xs ∈ b.block.denotes M δ i :=
  Generation.exists_iff M eqs b.all_conjunctive xs

theorem check_core_iff (xs : Args T b.sig δ i) :
    (∃ v, b.check M eqs i v = some xs) ↔
      Binders.applyPred (b.sig i).types ((Compile.declaration b.block i).value (Compile.model M) δ) xs = true :=
  (b.check_iff M δ eqs i xs).trans (Compile.eval_declaration M δ b.block i xs).symm

theorem check_hol_iff {d : Nat} {Δ : Ctx b.ps.length d} (q : Atom w.frag b.sig Δ) (ρ : Env δ Δ)
    (Q : Model ⟨Compile.Quantifier⟩)
    (ν : @HOL.FreeEnv _ (Core.ToHOL.families (Compile.language w.frag) δ)) :
    (∃ v, b.check M eqs q.rel v = some (q.fact M δ ρ).2) ↔
      @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (Indreln.ToHOL.model M Q) δ)
        _ _ ν (Core.ToHOL.env _ δ ρ) (Indreln.ToHOL.query b.block q).tm .boolTy true :=
  (b.check_iff M δ eqs q.rel _).trans (Indreln.ToHOL.eval_query_iff M Q δ ν b.block q ρ).symm

variable (j : Functions rs i) {fuel : Nat} {ys : (b.mode i j).Tuple T δ true}
  {v : Generation.Mode.Result ((b.mode i j).Payload T δ b.block) (b.mode i j).choice}

theorem execute_sound (h : b.execute M eqs i j fuel ys = .ok v)
    {a} (ha : a ∈ Generation.Mode.observe (b.mode i j).choice v) :
    ∃ xs ∈ b.block.denotes M δ i, ∃ wit, (b.mode i j).project true xs = ys ∧
      b.check M eqs i wit = some xs ∧ (b.mode i j).pack xs wit = a :=
  (b.mode i j).execute_sound M eqs h ha

theorem list_iff (hl : (b.mode i j).choice = .list) (h : b.execute M eqs i j fuel ys = .ok v)
    (zs : (b.mode i j).Tuple T δ false) :
    zs ∈ (Generation.Mode.observe (b.mode i j).choice v).map Prod.fst ↔
      ∃ xs ∈ b.block.denotes M δ i,
        (b.mode i j).project true xs = ys ∧ (b.mode i j).project false xs = zs :=
  (b.mode i j).list_iff M eqs b.all_conjunctive hl h zs

end Linked
end Silmaril.Logic.Lem.Indreln.Source
