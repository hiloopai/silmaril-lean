module

public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Thms
public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Lift

/-! Restore, run the original body, then record at feedback. The two round
orders give Neel Krishnaswami's pure-map square for projection of the result. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open Pool.UniformSwap.Contact.Descendants
open scoped Pointwise ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {s D : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)}

namespace Arrow

variable {V : Type} [Nominal A V]

private theorem validBranch (c : Arrow s (known P) (branch Z (known Q)))
    (x : X) (p : State A) (base : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X))
    (m : (x, p) ∈ known P D) :
    ValidRuns (model A).Mt (thr A).sem (fun U => sumPost (namesPost Set.univ U) (namesPost Q U))
      (fun _ => ∅) D (c.run x) p := by
  have v := (c.safe D x p base hx m).validRuns (fun _ _ h => (branch Z (known Q)).monotone h)
    (fun _ _ _ => subset_rfl)
  apply (v.names Heap.w1).conseq _ (fun _ => subset_rfl)
  rintro _ ⟨y | y, q⟩ m
  · exact m
  exact m.1

variable (c : Arrow s (known P) (branch Z (known P))) (d : Arrow s (known Q) (branch Z (known Q)))
  (f : X → Y) (hs : FunSupports (↑s : Set A) f)
  (adm : ∀ D x p, (x, p) ∈ known P D → (f x, p) ∈ known Q D)

theorem projectionSquare (hp : Respects s P) (hq : Respects s Q)
    (le : Below (c.seq (projection f hs adm).edge) ((projection f hs adm).seq d))
    (ge : Below ((projection f hs adm).seq d) (c.seq (projection f hs adm).edge)) :
    Designated.Ref.RunLimit.Square (poolEqRuns A) Set.univ P Q s c.run d.run f := by
  refine ⟨supports_set (fun _ _ _ _ => trivial),
    supports_set (fun π fix v h => hp π fix _ _ h), supports_set (fun π fix v h => hq π fix _ _ h),
    c.sup, d.sup, hs, fun x p mem _ => (adm (supp p) x p ⟨mem, subset_rfl⟩).1,
    fun _ => validBranch c, fun _ => validBranch d, ?_⟩
  intro D x p base hx m
  let k := projection f hs adm
  have map : (k.edge (V := Z)).run = Tree.rmap f := by
    funext y
    cases y with
    | inl _ => rfl
    | inr _ => exact Tree.ret_bind _ _
  have lk : (c.seq k.edge).run x = Tree.bind (c.run x) (Tree.rmap f) := by rw [← map]; rfl
  have rk : (k.seq d).run x = d.run (f x) := Tree.ret_bind _ _
  rw [← lk, ← rk]
  exact ⟨validBranch _ _ _ base hx m, validBranch _ _ _ base hx m, le D x p base hx m, ge D x p base hx m⟩

end Arrow

namespace LocalMap

open Arrow

variable (a : LocalMap s P Q) (perm : Respects s P)
  (c : Arrow s (known P) (branch Z (known P))) (d : Arrow s (known Q) (branch Z (known Q)))

def instrument := ((a.restore perm).lift.seq c).seq a.save.lift.edge

theorem square (perm' : Respects s Q) (one : ∀ x p, (x, p) ∈ P → (model A).Mt.OneOut (a.run x) p.1)
    (le : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d)) (ge : Arrow.Below (a.lift.seq d) (c.seq a.lift.edge)) :
    Designated.Ref.RunLimit.Square (poolEqRuns A) Set.univ a.saved Q s (instrument a perm c).run d.run Prod.fst := by
  have proj := a.project
  have cert := a.certain perm one
  have pos := a.possible perm
  rw [a.lift_proj] at proj cert pos
  let r := (a.restore perm).lift
  refine projectionSquare _ d Prod.fst (fun _ _ _ => rfl) a.mem_proj (a.saved_perm perm) perm' ?_ ?_
  · have side := (proj.2.tag (V := Z)).pre (r.seq c)
    rw [edge_seq, ← assoc, assoc r c a.lift.edge] at side
    have step := cert.post d
    rw [assoc] at step
    exact side.trans ((le.pre r).trans step)
  have side := (proj.1.tag (V := Z)).pre (r.seq c)
  rw [edge_seq, ← assoc, assoc r c a.lift.edge] at side
  have step := pos.post d
  rw [assoc] at step
  exact step.trans ((ge.pre r).trans side)

theorem descend
    (sq : Designated.Ref.RunLimit.Square (poolEqRuns A) Set.univ a.saved Q s
      (instrument a perm c).run d.run Prod.fst)
    (win : (poolEqRuns A).Unif ∨
      ∀ v ∈ a.saved, Founded (model A).Mt (thr A).sem s (instrument a perm c).run Prod.fst v) :
    Arrow.Below c.loop (a.lift.seq d.loop) := by
  let b := instrument a perm c
  have upright : Arrow.Below b.loop (a.proj.lift.seq d.loop) := by
    rw [a.lift_proj]
    intro D z p base hz m
    change LeRet _ _ _ _ (Tree.bind (Tree.ret z.1) _) _
    rw [Tree.ret_bind]
    rcases win with pure | all
    · exact (pure sq.exitSupp sq.leftSupp sq.rightSupp sq.left sq.right sq.map sq.transport trivial
        sq.valid sq.valid' sq.commutes base hz m).2.2.1
    exact (unif_of_founded sq base (SSA.Ref.supp_of_supports_ret hz) (all _ m.1) m).2.2.1
  have old := ((a.undo perm).2.post c).feedback
  rw [ident_seq, assoc, roll] at old
  have new := a.project.2.post d.loop
  rw [assoc] at new
  exact old.trans ((upright.pre a.save.lift).trans new)

end LocalMap
end
end SSA.LoopConversion.SilentTransfer.Proofs
