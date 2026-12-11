module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Source
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Source

/-! # Lexical dictionary semantics and simultaneous unfolding -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
open Core

/-- The plain recursive local is exactly the unique value of a call
to the qualified export. Each rigid goal selects its own local slot,
irrespective of later instance declarations. -/
theorem Orders.call_iff {n k : Nat} {T : TypeModel} {S : Signature n k} {p : Prefix n} {F : Fragment}
    (a : Orders S p) (unique : p.needs.Nodup) (g : Hom a.publicSig.fragment F)
    (M : @Model T F) (δ : TyEnv n) (ds : Env δ p.domains) (rs : List (Classes.Entry F))
    {d} {Γ : Ctx n d} (ρ : Env δ Γ) (i : Fin k) (v : Val δ (ctx S i)) :
    Classes.Denotes M rs δ (p.bindings.values ds) (a.sourceCall g i) ρ v ↔
      v = locals S p ((shared S p).table (a.toShared (M.reduct g)) δ) ds i :=
  Proofs.call_iff a unique g M δ ds rs ρ i v

namespace Origin
variable {w s info ps xs S p a} (o : Origin w s info ps xs S p a)
    {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model)

include hd in
theorem denotes_iff (f : Table (shared S p) δ Id) (ds : Env δ p.domains) (i : Fin xs.length)
    (v : Val δ (ctx S i)) :
    Classes.Denotes M o.entries δ ((p.scheme (ctx S i)).arguments ds) (o.original i) (locals S p f ds) v ↔
      v = locals S p (step o.bodies M δ f) ds i :=
  Proofs.denotes o M δ hd f ds i v

include hd in
theorem equations_iff (f : Table (shared S p) δ Id) :
    o.Equations M δ f ↔ step o.bodies M δ f = f :=
  Proofs.equations o M δ hd f

theorem targets_source_iff (N : @Model T (w.frag.sum a.publicSig.fragment))
    (data : (N.reduct Hom.left).reduct w.data = Data.model) :
    ClosedTargets (a.sides o.bodies) N ↔ ∀ η,
      o.Equations (N.reduct Hom.left) η ((shared S p).table (a.toShared (N.reduct Hom.right)) η) := by
  rw [a.targets_iff]; unfold solutions
  exact forall_congr' fun η => (o.equations_iff _ η data _).symm

include hd in
theorem relation_iff (all : ∀ η, Solution o.bodies M η) (v : Model a.publicSig.fragment) :
    o.relation ⟨T, M⟩ v ↔ v = a.toPublic (Solution.model all) :=
  (o.targets_source_iff (M.sum v) hd).symm.trans (a.targets_unique (M.sum v) all)

/-- An admitted old interpretation needs its own solutions. Solving
only the designated runtime cannot justify a different import model. -/
theorem unique_expansion (C : Development.Contract w.frag) (old : Interpretation w.frag) (ok : old ∈ C.admitted)
    (data : letI := old.types; old.terms.reduct w.data = Data.model)
    (all : letI := old.types; ∀ η, Solution o.bodies old.terms η) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives o.relation)).admitted, N.reduct Hom.left = old :=
  letI := old.types
  Development.primitives_unique C _ old ok ⟨a.toPublic (Solution.model all),
    (o.relation_iff _ data all _).mpr rfl, fun v h => (o.relation_iff _ data all v).mp h⟩

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
