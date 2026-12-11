module

public import Silmaril.Logic.Lem.Recursion.Iteration.Group
import Silmaril.Logic.Lem.Recursion.Iteration.Thms
import Silmaril.Logic.Lem.Directives.Inline.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Proofs
open Core Directives.Inline
variable {I : TypeModel} {n : Nat} {F : Fragment} {d a : Ty n}
  (p : Kernel F d a) (M : Model F) (δ : TyEnv n) (dm : Val δ d) (f : Val δ (endo a)) (x y : Val δ a)

private theorem env :
    (fun i => (unpack i).eval (M.sum Data.model) δ ((emptyEnv δ).push (callKey dm f x).2)) =
      (((emptyEnv δ).push dm).push f).push x := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)) i

private theorem project {t : Ty n} (u : Term F (inputs d a) t) :
    (subst unpack (u.map Hom.left)).eval (M.sum Data.model) δ ((emptyEnv δ).push (callKey dm f x).2) =
      u.eval M δ ((((emptyEnv δ).push dm).push f).push x) := by
  erw [eval_subst, env, Term.eval_map]
  rfl

private theorem oneStep (q : Table (sig d a) δ Option) :
    p.group.step (M.sum Data.model) q (callKey dm f x) =
      if (p.loop M δ dm f).stop x then some x else q (callKey dm f ((p.loop M δ dm f).next x)) := by
  simp only [Group.step, Group.frame, Kernel.group, Rules.select, Clause.plain, Body.tail, Body.run,
    Term.eval]
  erw [project, project]
  change (if (p.loop M δ dm f).stop x then some x else
    q (callKey dm f ((p.loop M δ dm f).next x)) >>= pure) = _
  rw [bind_pure]

theorem depth (j : Nat) :
    p.group.eval (M.sum Data.model) δ (j+1) (callKey dm f x) =
      if (p.loop M δ dm f).hit x j then some ((p.loop M δ dm f).bounded j x) else none := by
  induction j generalizing x with
  | zero => rw [Group.eval, oneStep]; rfl
  | succ j ih =>
    rw [Group.eval, oneStep, ih]
    cases h : (p.loop M δ dm f).stop x <;> simp [Loop.hit, Loop.bounded, h]
    rfl

theorem trace :
    y ∈ p.group.denote (M.sum Data.model) δ (callKey dm f x) ↔ (p.loop M δ dm f).Trace x y := by
  rw [Group.mem_denote_iff, Loop.trace_iff]
  constructor
  · rintro ⟨_ | j, h⟩
    · cases h
    · rw [depth] at h
      split at h
      · rename_i hit
        cases Option.some.inj h
        exact ⟨j, rfl, hit⟩
      · cases h
  · rintro ⟨j, rfl, h⟩
    exact ⟨j+1, by rw [depth, Loop.hit, ite_eq_left h]⟩

theorem completion (q : ForallNat) :
    p.solution M δ dm .unbounded q f x =
      p.group.complete (M.sum Data.model) δ ((sig d a).uniform (fun b => (b.denote δ).point)) (callKey dm f x) := by
  classical
  let L := p.loop M δ dm f
  let point := (a.denote δ).point
  let outside := (sig d a).uniform (δ := δ) (fun b => (b.denote δ).point)
  change L.complete q (fun _ => point) x = p.group.complete _ _ outside _
  by_cases h : L.Domain x
  · obtain ⟨v, t⟩ := h
    exact (L.completes q (fun _ => point) x v t).trans
      (p.group.completes_complete _ _ outside _ v ((trace p M δ dm f x v).mpr t)).symm
  · have miss : ¬(p.group.denote (M.sum Data.model) δ (callKey dm f x)).Dom := by
      rintro dom
      exact h ⟨_, (trace p M δ dm f x _).mp (Part.get_mem dom)⟩
    exact (L.complete_outside q (fun _ => point) h).trans (Part.getOrElse_of_not_dom _ miss point).symm

end Silmaril.Logic.Lem.Recursion.Iteration.Proofs
