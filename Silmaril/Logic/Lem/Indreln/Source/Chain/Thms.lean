module

public import Silmaril.Logic.Lem.Indreln.Source.Chain.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Chain

/-! # Least semantics and checker correctness across original declaration boundaries -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Chain

open Core Generation Adapter

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  (B : Block F σ) (level : Fin m → Nat) (M : Model F) (δ : TyEnv n)

variable {δ} (C : Nat → Relations T σ δ → Prop)

theorem layered {X : Relations T σ δ} (least : IsLeast {Z | ∀ k, C k Z} X)
    (locality : ∀ k Y Z, (∀ j, level j ≤ k → Y j = Z j) → C k Y → C k Z)
    (top : ∀ k Z, (∀ j, level j = k → Z j = Set.univ) → C k Z) : Layered level C X :=
  Proofs.layered level C least locality top

theorem layered_unique {X Y : Relations T σ δ}
    (x : Layered level C X) (y : Layered level C Y) : X = Y :=
  Proofs.layered_unique level C x y

variable (δ)

theorem sequential (ord : Ordered B level) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true) :
    Sequential B level M δ (B.denotes M δ) :=
  Proofs.sequential B level M δ ord hc

theorem unique {X Y : Relations T σ δ}
    (x : Sequential B level M δ X) (y : Sequential B level M δ Y) : X = Y :=
  Proofs.unique B level M δ x y

namespace Run

variable {f : Surface.File} {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  (c : Run f) (b : Linked E w s c.relations c.clauses)

theorem ordered : Ordered b.block c.rank :=
  Proofs.ordered c b

theorem sequential_iff (m₀ : Model w.frag) (env : TyEnv b.ps.length) (X : Relations T b.sig env) :
    Sequential b.block c.rank m₀ env X ↔ X = b.block.denotes m₀ env :=
  let h := sequential b.block c.rank m₀ env (c.ordered b) b.all_conjunctive
  ⟨fun hx => unique _ _ _ _ hx h, fun eq => eq.symm ▸ h⟩

/-- The range of the actual checker consists exactly of the tuples in
the unique sequential least interpretation. No search mode is needed. -/
theorem checker_iff (C : Carriers b T) (m₀ : Model w.frag) (env : TyEnv b.ps.length)
    {X : Relations T b.sig env} (seq : Sequential b.block c.rank m₀ env X)
    (i : Fin c.relations.length) (h : (c.relations.get i).check.isSome)
    {test : Val env (Item.checker (b := b) i h).type}
    (ok : Meaning b C m₀ env (.checker i h) test) (xs : Args T b.sig env i) :
    (∃ v, (C.results.maybeAt env _).symm (test v) = some (bundle C.results env (b.sig i).types xs)) ↔
      xs ∈ X i := by
  rw [(c.sequential_iff b m₀ env X).mp seq]
  exact checker_exact b C m₀ env i h ok xs

private theorem occurs (ds : List Surface.Decl) (d : Surface.Decl) (rest : List Surface.Decl) (k) :
    Elaboration.Occurs d.val k (ds ++ d :: rest) k := by
  induction ds with
  | nil => cases d; exact .head
  | cons _ _ ih => exact .tail ih

theorem source {inputs name} (mem : c.file ∈ inputs) (hn : Elaboration.moduleName f = some name) :
    Elaboration.InSources inputs [name] (.relations .all c.relations c.clauses) :=
  ⟨c.file, mem, name, hn, occurs c.before c.declaration c.after [name]⟩

/-- Canonical keys, reduct to the preceding runtime and generated symbol
equations survive all remaining jobs and imports. -/
theorem linked {r : Elaboration.Rules} {D inputs name} (own : OwnsRelations r)
    (dev : Elaboration.DevelopmentWith r D inputs) (mem : c.file ∈ inputs)
    (hn : Elaboration.moduleName f = some name) (on : Elaboration.selected r.target .all) :
    ∃ (u : Elaboration.World) (a : Elaboration.Scope) (l : Linked (environment a) u a c.relations c.clauses),
      a.path = [name] ∧ Advertised l ∧ Represents l dev.world.frame ∧
      ∀ e, Sequential l.block c.rank u.runtime e (l.block.denotes u.runtime e) := by
  obtain ⟨u, a, l, hp, names, rep⟩ := source_relations own dev (c.source mem hn) on
  exact ⟨u, a, l, hp, names, rep, fun e => (c.sequential_iff l u.runtime e _).mpr rfl⟩

end Run
end Silmaril.Logic.Lem.Indreln.Source.Chain
