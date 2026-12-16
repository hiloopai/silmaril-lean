module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig}

theorem unfolds (γ : I.env Γ) :
    (realize I active).den γ = Tree.node (call I) (fun _ => (realize I active).den γ) := by
  let c : PUnit → I.T (PUnit ⊕ PUnit) := fun _ =>
    (Tree.op (call I)).bind (fun _ => Tree.ret (.inr .unit))
  change Tree.bind (Tree.dagger c .unit) Tree.ret = Tree.node (call I)
    (fun _ => Tree.bind (Tree.dagger c .unit) Tree.ret)
  rw [Tree.bind_ret]
  conv_lhs => rw [Tree.dagger_fix]
  simp only [c, Tree.op, Tree.bind_node, Tree.ret_bind]
  rfl

theorem ready_all (h : ∀ w, Enabled I w) : (Assn.top (I := I) (Γ := Γ)).Entails (ready I Γ) := by
  intro _ _ _ _ _ _ _
  refine ⟨fun _ => True, ?_, trivial⟩
  intro w _
  obtain ⟨O, he, hn⟩ := h w
  exact ⟨O, he, hn, fun _ _ _ => trivial⟩

variable {c : I.T PUnit} (loop : c = Tree.node (call I) (fun _ => c))
    {R : W → Prop} (inv : Stable I R)

include loop in
theorem edge {B w w' t} (s : I.M.Step c w B t w') :
    t = c ∧ ∃ O, I.mach.step ⟨.tick, .unit⟩ w = some O ∧ Res.mk B (PUnit.unit, w') ∈ O := by
  obtain ⟨a, κ, O, b, he, ht, hb, _, _, _, rfl⟩ := s
  have h := loop.symm.trans he
  obtain rfl := Tree.node_act_inj h
  obtain rfl := Tree.node_inj h
  exact ⟨rfl, O, ht, hb⟩

include loop in
theorem no_exit {w B y w'} (e : I.M.Exits c w B y w') : False := by
  generalize h : c = t at e
  induction e with
  | ret => exact Tree.ret_ne_node _ _ _ (h.symm.trans loop)
  | step s _ ih =>
    subst_vars
    exact ih (edge loop s).1.symm

include loop inv in
theorem safe {w} (hw : R w) : ¬ I.M.Faults c w := by
  have closed {w u t} (r : I.M.Reaches c w t u) (hw : R w) : t = c ∧ R u := by
    generalize he : c = a at r
    induction r with
    | refl => exact ⟨rfl, hw⟩
    | step s _ ih =>
      rw [← he] at s
      obtain ⟨eq, O, ho, hb⟩ := edge loop s
      obtain ⟨_, hh, _, ok⟩ := inv _ hw
      obtain rfl := Option.some.inj (ho.symm.trans hh)
      obtain ⟨h, hh⟩ := ih (ok _ _ hb) eq.symm
      exact ⟨(h.trans eq).trans he, hh⟩
  rintro ⟨t, u, a, κ, r, he, fault⟩
  obtain ⟨rfl, hu⟩ := closed r hw
  obtain rfl := Tree.node_act_inj (loop.symm.trans he)
  obtain ⟨O, ho, _⟩ := inv u hu
  exact Option.some_ne_none O (ho.symm.trans fault)

include loop inv in
theorem diverges {w} (hw : R w) {s : Finset N} (hc : Supports (↑s : Set N) c) : I.M.Diverges c w := by
  refine ⟨fun t u => t = c ∧ R u, ⟨rfl, hw⟩, ?_⟩
  rintro t u ⟨ht, hu⟩
  subst t
  obtain ⟨O, he, ⟨o, ho⟩, ok⟩ := inv u hu
  obtain ⟨B, ⟨x, v⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (s ∪ supp u)
  let B' := B ∩ supp (x, v)
  have mem : Res.mk B' (x, v) ∈ O := by rwa [Res.mk_inter_supp]
  have dis := hd.mono_left (Finset.inter_subset_left (s₂ := supp (x, v)))
  refine .inr ⟨B', c, v, ?_, rfl, ok _ _ mem⟩
  exact ⟨call I, _, O, x, loop, he, mem, Finset.inter_subset_right,
    ⟨s, hc, dis.mono_right Finset.subset_union_left⟩, dis.mono_right Finset.subset_union_right, rfl⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
