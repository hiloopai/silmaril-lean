module

public import Silmaril.SSA.SafeTransfer.Examples.Defs
import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

public section

namespace SSA.Machine.SafeTransfer.Examples

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Proofs.draw_enabled (a : (sig 𝔸).Act) (w : World 𝔸) :
    (machine 𝔸).step a w ≠ none ∧ (machine 𝔸).step a w ≠ some ∅ := by
  refine ⟨Option.some_ne_none _, fun e => ?_⟩
  have he : (Set.range fun b : 𝔸 => Res.mk (∅ : Finset 𝔸) (b, w)) = ∅ := Option.some.inj e
  obtain ⟨b⟩ := Infinite.nonempty 𝔸
  have hb := Set.mem_range_self (f := fun b : 𝔸 => Res.mk (∅ : Finset 𝔸) (b, w)) b
  rw [he] at hb
  exact hb

variable {X : Type} [Nominal 𝔸 X] {κ : 𝔸 → Tree (sig 𝔸).R X} {D : Finset 𝔸}
  {h : World 𝔸} {Q : Finset 𝔸 → Set (X × World 𝔸)}

private theorem draw_step {w w' : World 𝔸} {B N : Finset 𝔸} {c : Tree (sig 𝔸).R X}
    (hs : (machine 𝔸).StepN (Tree.node (draw 𝔸) κ) w B N c w') :
    ∃ b : 𝔸, c = κ b ∧ w' = w ∧ b ∈ N := by
  obtain ⟨a, κ', Os, b, e, ho, hm, _, _, _, rfl, rfl⟩ := hs
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  obtain rfl := Option.some.inj ho
  obtain ⟨b', hb⟩ := hm
  refine ⟨b, rfl, congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty hb.symm).1, ?_⟩
  rw [supp_prod, supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

private theorem draw_safe
    (hc : Supports (↑D : Set 𝔸) (Tree.node (R := (sig 𝔸).R) (draw 𝔸) κ))
    (hk : ∀ E, D ⊆ E → ∀ b ∈ E, (machine 𝔸).Safe {emp} E (κ b) h Q) :
    (machine 𝔸).Safe {emp} D (Tree.node (draw 𝔸) κ) h Q := by
  let R := fun D c h => (machine 𝔸).Safe {emp} D c h Q
  refine ⟨(machine 𝔸).SafeF {emp} Q R, ⟨hc, ?_, ?_⟩,
    fun _ _ _ hf => hf.mono (fun _ _ _ hs => hs.unfold)⟩
  · exact fun x e => (Tree.ret_ne_node x _ _ e.symm).elim
  · intro s hs g w hI hj hg
    refine ⟨fun a _ _ => (Proofs.draw_enabled a w).1, fun _ _ _ _ st _ => ?_⟩
    obtain ⟨b, rfl, rfl, hb⟩ := draw_step st
    exact ⟨h, s, hs, hI, hj, hg, hk _ (Finset.subset_union_left.trans Finset.subset_union_left)
      b (Finset.mem_union_right _ hb)⟩

private theorem draw_progress
    (hk : ∀ b E h, (machine 𝔸).FramedProgress True (E, κ b, h)) :
    (machine 𝔸).FramedProgress True (D, Tree.node (draw 𝔸) κ, h) := by
  refine .intro (fun _ => ⟨Ne.symm (Tree.bot_ne_node _ _),
    fun a _ _ _ w _ => (Proofs.draw_enabled a w).2⟩) ?_
  rintro ⟨E, c, h'⟩ ⟨_, _, _, _, _, _, st, _⟩
  obtain ⟨b, e, _⟩ := draw_step st
  change c = κ b at e
  subst c
  exact hk b E h'

private theorem ret_progress (x : X) :
    (machine 𝔸).FramedProgress True (D, Tree.ret x, h) := by
  refine .intro (fun _ => ⟨Ne.symm (Tree.bot_ne_ret x),
    fun a κ e => (Tree.ret_ne_node x a κ e).elim⟩) ?_
  rintro _ ⟨_, _, _, _, _, _, ⟨a, κ, _, _, e, _⟩, _⟩
  exact (Tree.ret_ne_node x a κ e).elim

omit [Infinite 𝔸] in
private theorem smul_draw (π : FinPerm 𝔸) (κ : 𝔸 → Tree (sig 𝔸).R X) :
    π • Tree.node (draw 𝔸) κ = Tree.node (draw 𝔸) fun b => π • κ (π⁻¹ b) :=
  Tree.smul_node_mk (S := sig 𝔸) π () () κ

private theorem twice_safe (D : Finset 𝔸) (h : World 𝔸) :
    (machine 𝔸).Safe {emp} D (twice 𝔸) h (observed 𝔸 h) := by
  have hsup : Supports (↑D : Set 𝔸) (twice 𝔸) := by
    intro π _
    unfold twice
    rw [smul_draw]
    congr 1
    funext a
    rw [smul_draw]
    congr 1
    funext b
    rw [Tree.smul_ret]
    change Tree.ret (π (π⁻¹ a), π (π⁻¹ b)) = _
    rw [FinPerm.apply_inv_self, FinPerm.apply_inv_self]
  refine draw_safe hsup fun E he a ha => ?_
  have hsub := Tree.supports_sub_of_supports (S := sig 𝔸) (k := ()) (v := ())
    hsup he (r := a) (fun π hπ => hπ a ha)
  refine draw_safe hsub fun F hf b hb => ?_
  exact safe_ret (Tree.supports_sub_of_supports (S := sig 𝔸) (k := ()) (v := ())
    hsub hf (r := b) (fun π hπ => hπ b hb)) ⟨hf ha, hb, rfl⟩

theorem Proofs.twice_total (D : Finset 𝔸) (h : World 𝔸) (τ : Tok 𝔸 𝔸)
    (Sp : PostP 𝔸 (World 𝔸) 𝔸) (m : WithTop ℕ) (O : Finset ℕ) :
    (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0)
      (framedPost (observed 𝔸 h) τ O) Sp D (Tree.thr (twice 𝔸)) (h, τ) m O := by
  refine (twice_safe D h).safeTot ?_ τ Sp m O
  exact draw_progress fun a _ _ => draw_progress fun b _ _ => ret_progress (a, b)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Proofs.spin_unfold : spin 𝔸 = Tree.node (draw 𝔸) (fun _ => spin 𝔸) := by
  unfold spin
  conv_lhs => rw [Tree.dagger_fix, Tree.bind_node]
  congr 1
  funext b
  rw [Tree.ret_bind]
  rfl

omit [Infinite 𝔸] in
private theorem spin_supported (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (spin 𝔸) := by
  intro π _
  refine Tree.eq_of_bisim (fun t u => t = π • spin 𝔸 ∧ u = spin 𝔸) ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine .inr (.inr (.inr ⟨draw 𝔸, fun _ => π • spin 𝔸, fun _ => spin 𝔸, ?_,
    Proofs.spin_unfold, fun _ => ⟨rfl, rfl⟩⟩))
  exact (congrArg (π • ·) Proofs.spin_unfold).trans (smul_draw π _)

theorem Proofs.spin_safe (D : Finset 𝔸) (h : World 𝔸) (Q : Finset 𝔸 → Set (𝔸 × World 𝔸)) :
    (machine 𝔸).Safe {emp} D (spin 𝔸) h Q := by
  refine ⟨fun _ t _ => t = spin 𝔸, rfl, ?_⟩
  rintro D _ h rfl
  refine ⟨spin_supported D, ?_, ?_⟩
  · intro x e
    exact (Tree.ret_ne_node x _ _ (e.symm.trans Proofs.spin_unfold)).elim
  · intro s hs g w hI hj hg
    refine ⟨fun a _ _ => (Proofs.draw_enabled a w).1, fun B N c w' st _ => ?_⟩
    rw [Proofs.spin_unfold] at st
    obtain ⟨_, he, rfl, _⟩ := draw_step st
    exact ⟨h, s, hs, hI, hj, hg, he⟩

private theorem spin_self_step (a : 𝔸) :
    (machine 𝔸).FramedNext ({a}, spin 𝔸, emp) ({a}, spin 𝔸, emp) := by
  refine ⟨emp, emp, ∅, supp (a, (emp : World 𝔸)), emp, join_emp _, ?_,
    Finset.disjoint_empty_left _, join_emp _, ?_⟩
  · exact ⟨draw 𝔸, fun _ => spin 𝔸, _, a, Proofs.spin_unfold, rfl, ⟨a, rfl⟩,
      Finset.empty_subset _, ⟨{a}, spin_supported _, Finset.disjoint_empty_left _⟩,
      Finset.disjoint_empty_left _, rfl, rfl⟩
  · simp only [supp_prod, supp_name, NomSepAlg.supp_emp, Finset.union_empty, Finset.union_self]

theorem Proofs.spin_not_total (a : 𝔸) {Q : PostT 𝔸 (World 𝔸) 𝔸 𝔸}
    {Sp : PostP 𝔸 (World 𝔸) 𝔸} :
    ¬ (machine 𝔸).SafeTot True (handleSem 𝔸) (fun _ => 0) Q Sp {a} (Tree.thr (spin 𝔸))
      emp ⊤ ∅ := by
  intro hs
  have noLoop : ∀ x : FramedConfig 𝔸 (sig 𝔸) (World 𝔸) 𝔸, (machine 𝔸).FramedProgress True x →
      ¬ (machine 𝔸).FramedNext x x := by
    intro x hx
    induction hx with
    | intro _ _ ih => exact fun h => ih _ h h
  exact noLoop _ hs.framedProgress (spin_self_step a)

end SSA.Machine.SafeTransfer.Examples
