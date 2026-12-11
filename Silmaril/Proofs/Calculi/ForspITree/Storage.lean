module

public import Silmaril.Calculi.ForspITree.Defs
public import Silmaril.Calculi.Forsp.Thms

/-! # Projection of lawful storage by uniformity of iteration -/

public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot

variable (A : Carriers) [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]

private theorem classifyView (r : A.Result) :
    Sum.map id (fun c : A.Config => c.view id) (classifyStored A r) = classify (r.view id) := by
  cases r <;> rfl

variable [DecidableEq A.S] [LawfulEnv A.S A.Value A.E] [LawfulStack A.Value A.K]
variable (g : Rules A.S A.W)

private theorem roundView (c : A.Config) :
    (storedBody A g c >>= liftPure (Sum.map id (fun c : A.Config => c.view id))) =
      body g (c.view id) := by
  unfold storedBody body
  rw [dispatch_view (rules := g) id g rfl (fun _ => rfl)]
  cases dispatch g c with
  | transition r =>
    simp only [Dispatch.map_transition]
    exact (pure_bind _ _).trans (congrArg ITree.ret (classifyView A _))
  | request p rest =>
    simp only [Dispatch.map_request, id_eq, ITree.vis_bind]
    congr 1
    funext a
    refine (pure_bind _ _).trans (congrArg ITree.ret ?_)
    rw [classifyView, resume_view, Store.view_load]
    rfl

theorem storageView (c : A.Config) : denoteStored A g c = denote g (c.view id) := by
  let project := fun c : A.Config => c.view id
  have comm : (storedBody A g >=> liftPure (Sum.map id project)) = (liftPure project >=> body g) :=
    funext fun d => (roundView A g d).trans (pure_bind _ _).symm
  exact (congrFun (ITree.iterate_uniformity (storedBody A g) (body g) project comm) c).trans
    (pure_bind _ _)

end Silmaril.Calculi.ForspITree.Proofs
