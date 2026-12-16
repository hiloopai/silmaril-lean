module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/-!
# Total safety of an embedded base computation

Generalizes Neel Krishnaswami's `Safe.safeDTot_op` to unbounded trees.
If folding the least safety relation fails, either we reached bottom or
some framed step has a failing continuation. Persistence brings that
step back to the owned part, giving a divergence witness there.
-/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- Local actions can repeat an unframed outcome in any compatible frame,
after choosing a representative fresh for the frame. -/
theorem mustNb_of_local {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hL : Acts M.LocalAct c)
    (hf : ¬ M.Faults c h) (hb : ¬ M.Blocked c h) : mustNb M X D c h := by
  rintro ⟨t, k, a, κ, hr, he, ho⟩
  have hn : M.step a k ≠ none := fun e => hf ⟨t, k, a, κ, hr, he, e⟩
  have ha := acts_of_reaches hL hr
  rw [he] at ha
  rcases ho with e | ⟨g, w, hj, hbad⟩
  · exact hn e
  cases hstep : M.step a k with
  | none => exact hn hstep
  | some O =>
    have hne : O ≠ ∅ := fun e => hb ⟨t, k, a, κ, hr, he, hstep.trans (congrArg some e)⟩
    obtain ⟨o, hoo⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨B, ⟨b, v⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp k ∪ supp g)
    rw [← Res.mk_inter_supp] at hoo
    have hd' := hd.mono_left (Finset.inter_subset_left (s₂ := supp (𝔸 := 𝔸) (b, v)))
    obtain ⟨hd1, hdg⟩ := Finset.disjoint_union_right.1 hd'
    obtain ⟨hda, hdk⟩ := Finset.disjoint_union_right.1 hd1
    obtain ⟨_, _, _, hh, hm⟩ := ha.node.1.move hn (join_emp k) hstep hoo
      Finset.inter_subset_right hda hdk (join_emp v) hj hdg
    rw [hbad] at hh
    rw [← Option.some.inj hh] at hm
    exact hm

theorem embed_total (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {h : W} {c : Tree S.R X}
    (hP : Acts M.PersAct c) (hs : M.Safe {emp} D c h Q) (hn : mustNb M X D c h) (hd : ¬ M.Diverges c h)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeDTot True sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'})
      Sp D (Tree.thrF c) (h, τ) m O := by
  let post : PostT 𝔸 W Fml X := fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}
  by_contra hf
  apply hd
  refine ⟨fun t k => ∃ d, Acts M.PersAct t ∧ M.Safe {emp} d t k Q ∧ mustNb M X d t k ∧
    ¬ M.SafeDTot True sem lvl post Sp d (Tree.thrF t) (k, τ) m O, ⟨D, hP, hs, hn, hf⟩, ?_⟩
  rintro t k ⟨d, hact, ht, hb, hbad⟩
  have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) ht.supports
  rcases t.cases with rfl | ⟨x, rfl⟩ | ⟨⟨j, v⟩, κ, rfl⟩
  · exact .inl rfl
  · rw [Tree.thrF_ret] at hsup hbad
    exact (hbad (safeDTot_ret hsup ⟨rfl, rfl, ht.ret_mem⟩)).elim
  · right
    by_contra hnext
    apply hbad
    rw [Tree.thrF_node_mk] at hsup ⊢
    refine safeDTot_base hsup fun g w hj => ?_
    obtain ⟨hnf, hst⟩ := ht.unfold.2.2 emp k g w rfl (join_emp k) hj
    have hok : ¬ obstruction M ⟨j, v⟩ k := fun h => hb ⟨_, _, _, _, .refl _ _, rfl, h⟩
    refine ⟨hnf _ κ rfl, fun _ e => hok (.inr ⟨_, _, hj, e⟩), fun B b w' ha hB => ?_⟩
    obtain ⟨O₁, he, ho, hsub, hw⟩ := ha
    have hsN : M.StepN (Tree.node (⟨j, v⟩ : S.Act) κ) w B (supp (b, w')) (κ b) w' :=
      ⟨_, _, O₁, b, rfl, he, ho, hsub, ⟨d, ht.supports, hB⟩, hw, rfl, rfl⟩
    obtain ⟨k', _, _, rfl, he', hj', hr⟩ := hst B _ _ _ hsN hB
    obtain rfl := join_func (join_emp k') he'
    have hsmall := hact.node.1.step_move hW (fun e => hok (.inl e)) hj hsN.step hj'
      (join_emp k) (join_emp k') (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
    refine ⟨k', hj', ?_⟩
    by_contra he''
    exact hnext ⟨B, κ b, k', hsmall, _, hact.node.2 b, hr, fun e => hb (Halts.step hsmall e), he''⟩

/-- K3(f) from an ordinary framed total triple, for a tree of local actions. -/
theorem triple_embed_total (hW : NomSepAlg.W1 𝔸 W)
    {P : Set W} {Q : Set (X × W)} {D : Finset 𝔸} {h : W} {c : Tree S.R X}
    (hL : Acts M.LocalAct c) (ht : M.TripleTotal c P Q) (hh : h ∈ P)
    (hc : Supports (↑D : Set 𝔸) c) (hq : Supports (↑D : Set 𝔸) Q)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeTot True sem lvl (fun O' _ => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q})
      Sp D (Tree.thr c) (h, τ) m O := by
  have hP := hL.mono fun _ ha => ha.persAct
  have hs := ht.1.safe hW (fun _ ha => ha) hP hq hc subset_rfl hh
  obtain ⟨hd, hb⟩ := ht.2 h hh _ _ (join_emp h)
  have hn := mustNb_of_local (D := D) hL (ht.1 h hh _ _ (join_emp h)).1 hb
  have he := (embed_total (sem := sem) (lvl := lvl) hW hP hs hn hd τ Sp m O).safeTot
  rwa [Tree.forget_thrF] at he

/-- Relax the level checks as well as switching from the least to the greatest
relation. The child of a fork has a weaker stop condition in partial mode. -/
theorem total_to_partial {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot True sem lvl Q Sp D c p m O) : M.SafeT False sem lvl Q Sp D c p m O := by
  refine SafeTot.induction (P := M.SafeT False sem lvl) ?_ hs
  intro Q Sp D c p m O hF
  have h := hF.mono fun _ _ _ _ _ _ _ ht => ht.2
  refine SafeT.fold
    { sup := h.sup, bot := fun _ => id, ret := h.ret, stop := h.stop, detach := h.detach,
      destroy := h.destroy, base := ?_, fork := ?_, join := ?_, newlock := ?_, acquire := ?_, release := ?_ }
  · intro k v κ he g w hj
    obtain ⟨hf, _, hk⟩ := h.base k v κ he g w hj
    exact ⟨hf, False.elim, hk⟩
  · intro κ he
    obtain ⟨Qf, pc, pp, hf, hj, _, hk⟩ := h.fork κ he
    exact ⟨Qf, pc, pp, hf, hj, False.elim, fun a ha =>
      ⟨(hk a ha).1.conseq (fun _ _ => subset_rfl) (fun _ _ _ hq => ⟨hq.1, False.elim⟩), (hk a ha).2⟩⟩
  · intro a κ he
    obtain ⟨Qf, p₀, hj, _, hk⟩ := h.join a κ he
    exact ⟨Qf, p₀, hj, False.elim, hk⟩
  · intro κ he
    obtain ⟨Rf, pR, p₀, hf, hm, hj, _, hk⟩ := h.newlock κ he
    exact ⟨Rf, pR, p₀, hf, hm, hj, False.elim, hk⟩
  · intro l κ he
    obtain ⟨cl, p₀, hh, hj, _, hk⟩ := h.acquire l κ he
    exact ⟨cl, p₀, hh, hj, False.elim, hk⟩
  · intro l κ he
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', _, hk⟩ := h.release l κ he
    exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', False.elim, hk⟩

end SSA.ClosedPoolSafety.Proofs
