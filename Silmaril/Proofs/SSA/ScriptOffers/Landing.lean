module

public import Silmaril.SSA.ScriptOffers.Batch.Thms

/-! Reattach the post-cut target children to a source parent. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {w : Query v Z} {a : Reply w d τ} (k : Cut a)
  {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y}

/-- Every static landing has the knowledge and fit provided by
the actual reachable one. -/
theorem landing_known (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (h : a.landing k.pos k.peers k.image k.part k.token σ) :
    Known E (a.cores (k.pos+1)).1 σ k.peers.2.2 ∧ Fits (thr A).sem σ (E.part k.peers.2.2) := by
  obtain ⟨_, path, _, sub, state, fit, l⟩ :=
    k.land (s := (v.names, v.pool, v.state)) e hd ⟨subset_rfl, rfl, rfl⟩
  have kt := (Known.reach Heap.w1 path e.known).mono sub
  rw [Reply.landing_unique l h, state] at kt fit
  exact ⟨kt, fit⟩

omit [Nominal A X] in
/-- Undo the projected collection and switch only the parent.
The selected children still have the target continuation. -/
theorem reattach (h : a.landing k.pos k.peers k.image k.part k.token σ)
    (fit : Fits (thr A).sem σ (E.part k.peers.2.2))
    (ids : (a.cores (k.pos+1)).2.pool.dom ∪ (a.cores (k.pos+1)).2.out.dom ⊆ (a.cores (k.pos+1)).1)
    (side : Peers E) (u : (thr A).Tr Y) (state : side.2.2 = k.peers.2.2)
    (peer : side.1 = (k.peers.1.setThr v.root u k.part).putTok v.root k.token)
    (join : BigJoin (side.1.part (E.part side.2.2)) side.1.slots side.2.1)
    (peers : side.1.pool.dom ∪ side.1.out.dom ⊆ (a.cores (k.pos+1)).1) :
    BRel (thr A).sem E (Tree.go d) ((a.cores (k.pos+1)).withEnv side)
      ((a.cores (k.pos+1)).1, σ.setThr v.root u k.part, k.peers.2.2) := by
  have head := Reply.landing_head h
  obtain ⟨b, pending, selected, out, tok, removed, undo, bind, split⟩ := h
  have root := FMap.mem_dom_of_eq_some out
  obtain ⟨_, _, res, _, thread, _⟩ := undo.pend _ root
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (res.symm.trans out))
  obtain ⟨z, hz, _⟩ := bind.thr thread
  have sp := split.shift hz (cont_out_none bind v.root)
  rw [bind.tok, undo.tok, tok] at sp
  have swapped := sp.setThr_right (s := v.root) (FMap.val_erase_self _ _) (FMap.val_erase_self _ _) u k.part
  have same : ((k.peers.1.setThr v.root z k.part).putTok v.root k.token).setThr v.root u k.part =
      (k.peers.1.setThr v.root u k.part).putTok v.root k.token := by
    trans ((k.peers.1.setThr v.root z k.part).setThr v.root u k.part).putTok v.root k.token
    · cases k.token <;> rfl
    rw [Cfg.setThr_setThr]
  rw [same, ← peer] at swapped
  obtain ⟨total, full⟩ := fit
  have now : Fits (thr A).sem (σ.setThr v.root u k.part) (E.part side.2.2) := by
    rw [state]
    exact ⟨total, (fitsAt_setThr_tree head).mpr full⟩
  refine ⟨(pending.dropThr v.root).dropTok v.root, (selected.dropThr v.root).dropTok v.root,
    ?_, (bind.dropThr _).dropTok _, ?_, ids⟩
  · change Unret (a.cores (k.pos+1)).2.out.dom (a.cores (k.pos+1)).2 _
    rw [← removed]
    exact undo.resume root
  rw [← state]
  exact JRel.mk swapped join now subset_rfl peers

omit [Nominal A X] in
/-- A live selected child occurs in the landing and in every
replacement of the parent. Its part and optional token are the
reply's, and its tree is bound to the target continuation. -/
theorem landing_child (h : a.landing k.pos k.peers k.image k.part k.token σ)
    {s : A} {child : (thr A).Tr (Y ⊕ Z)} {p : Owned A}
    (live : (a.cores (k.pos+1)).2.pool.val s = some (child, p)) :
    s ≠ v.root ∧ σ.pool.val s = some (Tree.bind child (Tree.go d), p) ∧
      σ.tok.val s = (a.cores (k.pos+1)).2.tok.val s := by
  obtain ⟨b, pending, selected, out, _, removed, undo, bind, split⟩ := h
  rw [← removed] at live ⊢
  change b.pool.val s = _ at live
  have no : s ∉ b.out.dom := by
    intro hx
    obtain ⟨_, _, _, off, _⟩ := undo.pend s hx
    rw [off] at live
    cases live
  have neq : s ≠ v.root := fun eq => no (eq.symm ▸ FMap.mem_dom_of_eq_some out)
  obtain ⟨_, held, rfl⟩ := bind.thr ((undo.same s no).1.trans live)
  refine ⟨neq, split.pool.left held, ?_⟩
  rw [← split.tok_left (FMap.mem_dom_of_eq_some held), bind.tok, undo.tok]
  exact (FMap.val_erase_of_ne _ neq).symm

end SSA.Designated.SC.Std.ScriptOffers.Proofs
