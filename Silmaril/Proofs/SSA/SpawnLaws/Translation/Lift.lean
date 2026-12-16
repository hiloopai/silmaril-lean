module

public import Silmaril.SSA.SpawnLaws.Translation.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched)

private theorem dagger_unif (h : X → X') (f : X → Tree S.R (Y ⊕ X))
    (g : X' → Tree S.R (Y ⊕ X')) (comm : ∀ x,
      (f x).bind (Sum.elim (fun y => Tree.ret (.inl y)) (fun z => Tree.ret (.inr (h z)))) = g (h x))
    (x : X) : Tree.dagger f x = Tree.dagger g (h x) := by
  rw [Tree.dagger_eq_iter, Tree.dagger_eq_iter]
  rw [(Tree.contMonad S.R).iter_unif (fun p : PUnit × X => h p.2)
    (fun p => f p.2) (fun p => g p.2) (funext fun p => comm p.2)]

theorem iterS_lift (c : X → Tree S.R (Y ⊕ X)) (x : X) :
    s.iterS (fun i => Sched.lift 𝔸 (c i)) (x, Tree.fs 𝔸 (Tree.ret PUnit.unit)) =
      Sched.lift 𝔸 (Tree.dagger c x) := by
  unfold Sched.iterS
  conv_rhs => unfold Sched.lift; rw [Tree.dagger_bind]
  symm
  refine dagger_unif (fun x => (x, Tree.fs 𝔸 (Tree.ret PUnit.unit))) _ _ ?_ x
  intro i
  have hr : (Tree.ret (i, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Tree S.R (X × Th 𝔸 S)) =
      Sched.lift 𝔸 (Tree.ret i) := by rw [Sched.lift, Tree.ret_bind]
  rw [hr, s.seqS_lift_ret]
  simp only [Sched.lift, Tree.bind_assoc, Tree.ret_bind]
  congr 1
  funext z
  cases z <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind]

theorem inter_map (a : Tree S.R X) (b : Tree S.R Y) (f : X → X') (g : Y → Y') :
    s.inter (a.bind fun x => Tree.ret (f x)) (b.bind fun y => Tree.ret (g y)) =
      (s.inter a b).bind (fun p => Tree.ret (f p.1, g p.2)) := by
  let F := fun x : X => (Tree.ret (f x) : Tree S.R X')
  let G := fun y : Y => (Tree.ret (g y) : Tree S.R Y')
  let H := fun p : X × Y => (Tree.ret (f p.1, g p.2) : Tree S.R (X' × Y'))
  refine Tree.eq_of_bisim (fun u v => ∃ (a : Tree S.R X) (b : Tree S.R Y),
    (u = s.inter (a.bind F) (b.bind G) ∧ v = (s.inter a b).bind H) ∨
    (u = s.interL (a.bind F) (b.bind G) ∧ v = (s.interL a b).bind H) ∨
    (u = s.interR (a.bind F) (b.bind G) ∧ v = (s.interR a b).bind H)) ?_ ⟨a,b,.inl ⟨rfl,rfl⟩⟩
  rintro _ _ ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · by_cases ha : ∃ x, a = Tree.ret x
    · obtain ⟨_, rfl⟩ := ha
      left
      simp only [F, G, H, Tree.ret_bind, s.inter_ret_left, Tree.bind_assoc]
    by_cases hb : ∃ y, b = Tree.ret y
    · obtain ⟨_, rfl⟩ := hb
      left
      simp only [F, G, H, Tree.ret_bind, s.inter_ret_right, Tree.bind_assoc]
    push Not at ha hb
    rw [s.inter_eq (Tree.bind_ne_ret ha _) (Tree.bind_ne_ret hb _),
      s.inter_eq ha hb, Tree.bind_node]
    right; right; right
    refine ⟨_, _, _, rfl, rfl, fun x => ⟨a, b, Or.inr ?_⟩⟩
    by_cases eq : x = s.l
    · rw [ite_eq_left eq, ite_eq_left eq]; exact .inl ⟨rfl, rfl⟩
    · rw [ite_eq_right eq, ite_eq_right eq]; exact .inr ⟨rfl, rfl⟩
  · rcases Tree.cases a with rfl | ⟨_, rfl⟩ | ⟨op, κ, rfl⟩
    · left; rw [Tree.bot_bind, s.interL_bot, s.interL_bot, Tree.bot_bind]
    · left; simp only [F, G, H, Tree.ret_bind, s.interL_ret, Tree.bind_assoc]
    · right; right; right
      rw [Tree.bind_node, s.interL_node, s.interL_node, Tree.bind_node]
      exact ⟨_, _, _, rfl, rfl, fun x => ⟨κ x, b, Or.inl ⟨rfl, rfl⟩⟩⟩
  · rcases Tree.cases b with rfl | ⟨_, rfl⟩ | ⟨op, κ, rfl⟩
    · left; rw [Tree.bot_bind, s.interR_bot, s.interR_bot, Tree.bot_bind]
    · left; simp only [F, G, H, Tree.ret_bind, s.interR_ret, Tree.bind_assoc]
    · right; right; right
      rw [Tree.bind_node, s.interR_node, s.interR_node, Tree.bind_node]
      exact ⟨_, _, _, rfl, rfl, fun x => ⟨a, κ x, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem joinP_lift (a : Tree S.R X) (b : Tree S.R Y) :
    s.joinP (Sched.lift 𝔸 a) (Sched.lift 𝔸 b) = Sched.lift 𝔸 (s.inter a b) := by
  unfold Sched.joinP Sched.lift
  rw [inter_map, Tree.bind_assoc]
  simp only [Tree.ret_bind, Sched.pairTh, fs_ret_val, s.join2_ret_left]

end Silmaril.SSA.SpawnLaws.Proofs
