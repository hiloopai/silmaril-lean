module

public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Contract

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Written.Proofs
open Core Elaboration Development
variable {w v : World} {t : Surface.Target} {s : Scope} {b : Source.Binding} {e : Extension w v}
  {I : TypeModel} {M : @Model I w.frag}

theorem single (g : Single t e s b) {m} (ok : Assumptions g.lex s [] M m) (δ : TyEnv 0) (f : Val δ g.type) :
    g.Equation M m δ f ↔ f = g.code.value M δ := by
  unfold Single.Equation
  rw [← g.full.eval ok.1 ok.2.1 (ok.2.2 δ), Spine.Ordered.weaken_eval]

theorem three (g : Three t e s) {m} (ok : Assumptions g.lex s [] M m) (δ : TyEnv 0)
    (f : Val δ (fn g.a g.b)) (h : Val δ g.peer) :
    g.Equations M m δ f h ↔ g.group.Equations M δ f h := by
  unfold Three.Equations Group.Equations
  rw [← g.zero.eval ok.1 ok.2.1 (ok.2.2 δ), ← g.more.eval ok.1 ok.2.1 (ok.2.2 δ),
    ← g.other.eval ok.1 ok.2.1 (ok.2.2 δ)]
  dsimp only
  erw [Spine.Ordered.weaken_eval]
  rfl

theorem solves (g : Three t e s) {A C N} (ok : N ∈ (follow A e C).admitted) : g.Solves N := by
  let _ := N.types
  let M := N.terms.reduct e.hom
  have one := g.first.equation ok
  have two := g.second.equation ok
  refine ⟨one, two, fun m h => ?_⟩
  have good : ∀ δ, g.group.Equations M δ (N.terms _ g.first.symbol δ) (N.terms _ g.second.symbol δ) := by
    rw [one, two]
    exact (g.group.implements g.compiled _ _ _ M h.1 h.2.1 _ _).mpr ⟨rfl, rfl⟩
  exact ⟨fun δ => (three g h δ _ _).mpr (good δ),
    (g.group.targets_iff _ _ _ _ N.terms h.2.1).mpr good⟩

end Silmaril.Logic.Lem.Recursion.Clauses.Written.Proofs
