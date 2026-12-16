module

public import Silmaril.Proofs.SSA.WitnessCuts.Actions

/-! Pull safety and constraints on free outcomes back through an arbitrary
continuation. The recursive case uses a postfixed point, without a run bound. -/

@[expose] public section
noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std Nom SepAlg Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits (shape)
open Silmaril.SSA.RestrictiveExits.Sequential
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
    {X : Type} [Nominal N X]

private def tree : {p : sig.CTy} → RTm (model N) Γ l p → (model N).env Γ →
    (model N).lab (shape p) → (model N).T ((model N).lab l)
  | .reg, t, γ, _ => t.den γ
  | .lab _, t, γ, x => t.den γ x

private def goal (Q : Family (Heap N) X) (c : (model N).T X) : Set (Heap N) :=
  {w | (∃ D : Finset N, Supports (↑D : Set N) c) ∧ ¬ (model N).M.Faults c w ∧
    ∀ x h, (model N).M.Exits c w ∅ x h → h ∈ Q x}

private theorem next {f : SEOp} (hf : f ≠ .alloc) {v : (model N).ty (sig.esrc f)}
    {κ : (model N).ty (sig.etrg f) → (model N).T X} {Q : Family (Heap N) X}
    {C : Family (Heap N) ((model N).ty (sig.etrg f))}
    (cont : ∀ x, goal Q (κ x) ⊆ C x) :
    goal Q (Tree.bind ((model N).act f v) κ) ⊆ action (specs N) .unit f v C := by
  intro w h
  erw [Model.act, actT, Tree.op, Tree.bind_node] at h
  obtain ⟨⟨D, sup⟩, safe, ends⟩ := h
  apply exact_action hf v (fun e => safe ⟨_, _, _, _, .refl _ _, rfl, e⟩)
  intro O hO x g hp
  have st : (model N).M.Step
      (Tree.node (⟨.inl f, v⟩ : (model N).sig.Act) (fun x => Tree.bind (Tree.ret x) κ))
      w ∅ (κ x) g :=
    ⟨⟨.inl f, v⟩, _, O, x, rfl, hO, hp, Finset.empty_subset _, ⟨D, sup, Finset.disjoint_empty_left _⟩,
      Finset.disjoint_empty_left _, (Tree.ret_bind _ _).symm⟩
  refine cont x ⟨st.fs sup, ?_, ?_⟩
  · rintro ⟨_, _, _, _, path, node, fault⟩
    exact safe ⟨_, _, _, _, .step st path, node, fault⟩
  · intro z u e
    have run := Machine.Exits.step st e
    rw [Finset.empty_union] at run
    exact ends z u run

private theorem back (Q : Family (Heap N) X) (u : LTm sig Γ l p)
    (ok : ConcurrentSyntax.Within (fun f => f ≠ SEOp.alloc) u)
    (γ : (model N).env Γ) (κ : (model N).lab l → (model N).T X) (e : (model N).lab (shape p)) :
    goal Q (Tree.bind (tree (embed (model N) u) γ e) κ) ⊆
      wp (specs N) .unit (embed (model N) u) γ (fun z => goal Q (κ z)) e := by
  induction u with
  | stoup => rw [tree, embed, RTm.den, Tree.ret_bind]; exact le_rfl
  | fst _ a => exact a ok γ κ (.inl e)
  | snd _ a => exact a ok γ κ (.inr e)
  | pair _ _ a b =>
    cases e with
    | inl x => exact a ok.1 γ κ x
    | inr x => exact b ok.2 γ κ x
  | top => exact e.elim
  | lam _ a => exact a ok (γ,e) κ ()
  | app _ v a => exact a ok γ κ ((model N).val v γ)
  | let_ _ _ a | letpair _ _ a => exact a ok _ κ e
  | case v _ _ a b =>
    simp only [tree, embed, RTm.den, wp]
    cases (model N).val v γ
    · exact a ok.1 _ κ e
    · exact b ok.2 _ κ e
  | abort v => exact ((model N).val v γ).elim
  | op f v r a =>
    erw [tree, embed, RTm.den, Tree.bind_assoc]
    exact next ok.1 (fun x => a ok.2 (γ,x) κ ())
  | slet t r a b =>
    have eq : tree (embed (model N) (.slet t r)) γ e =
        Tree.bind (tree (embed (model N) r) γ e) ((embed (model N) t).den γ) := by
      cases ‹sig.CTy› <;> rfl
    rw [eq, Tree.bind_assoc]
    exact (b ok.2 γ _ e).trans (wp_mono (embed (model N) r) γ (a ok.1 γ κ) e)
  | fix s t a b =>
    let finish := fun y => Tree.bind ((embed (model N) s).den γ y) κ
    let go := fun x => Tree.bind (Tree.dagger ((embed (model N) t).den γ) x) finish
    let loop := fun x => goal Q (go x)
    intro w h
    erw [tree, embed, RTm.den, Tree.bind_assoc] at h
    refine ⟨loop, ?_, h⟩
    intro x
    have eq : go x = Tree.bind ((embed (model N) t).den γ x) (Sum.elim finish go) := by
      unfold go
      rw [Tree.dagger_fix, Tree.bind_assoc]
      congr 1
      funext z
      cases z <;> first | rfl | exact Tree.ret_bind _ _
    rw [show loop x = goal Q (go x) from rfl, eq]
    refine (b ok.2 γ _ x).trans (wp_mono (embed (model N) t) γ ?_ x)
    rintro (y|y)
    · exact a ok.1 γ κ y
    · exact le_rfl

theorem admits {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t : Lbl sig Γ l k}
    (ok : ConcurrentSyntax.Within (fun f => f ≠ SEOp.alloc) t)
    (h : Fits L (embed (model N) t) M) : Admits (specs N) .unit L (embed (model N) t) M := by
  intro γ x w hw
  let s := embed (model N) t
  obtain ⟨a,b⟩ := h γ x w hw
  have g : w ∈ goal (L.at γ) (Tree.bind (tree s γ x) Tree.ret) := by
    rw [Tree.bind_ret]
    exact ⟨⟨_, (s.funSupports_den γ).apply x⟩, a, fun z u e => b z u ⟨_, _, _, e, rfl⟩⟩
  refine wp_mono s γ ?_ x (back (L.at γ) t ok γ Tree.ret x g)
  exact fun z u h => h.2.2 _ _ (.ret _ _)

end SSA.WitnessCuts.Proofs
