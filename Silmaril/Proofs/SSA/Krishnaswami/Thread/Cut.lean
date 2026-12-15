module

public import Silmaril.SSA.Krishnaswami.Thread.Cut.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Cut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X Y : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y]

theorem proof_cut_node (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    cut (node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨k, v⟩ : S.Act) fun r => cut (κ r) := by
  have e : cutStep (node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨k, v⟩ : S.Act) fun r => ret (.inr (κ r)) :=
    cutStep_node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ
  rw [cut, dagger_fix, e, bind_node]
  refine congrArg _ (funext fun r => ?_)
  rw [ret_bind]
  rfl

theorem proof_cut_thr (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) :
    cut (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      ret (.inr (Tree.fs 𝔸 (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))) := by
  have e : cutStep (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      ret (.inl (.inr (Tree.fs 𝔸 (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)))) :=
    cutStep_node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ
  rw [cut, dagger_fix, e, ret_bind]
  rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_thr_cases (t : Tree (thrSigF 𝔸 Fml S).R X) :
    t = ⊥ ∨ (∃ x, t = ret x) ∨
      (∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X),
        t = node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) ∨
      ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
        (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
        t = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ := by
  rcases t.cases with h | h | ⟨⟨k | k, v⟩, κ, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨k, v, κ, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, v, κ, h⟩))

theorem proof_cut_thrF (c : Tree S.R X) :
    cut (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = bind c fun x => ret (.inl x) := by
  refine eq_of_bisim (fun u u' => ∃ c : Tree S.R X,
    u = cut (thrF c : Tree (thrSigF 𝔸 Fml S).R X) ∧ u' = bind c fun x => ret (.inl x)) ?_
    ⟨c, rfl, rfl⟩
  rintro _ _ ⟨c, rfl, rfl⟩
  rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [thrF_bot, cut_bot], bot_bind _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨.inl x, by rw [thrF_ret, cut_ret], ret_bind _ _⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨⟨k, v⟩, fun r => cut (thrF (κ r)),
      fun r => bind (κ r) fun x => ret (.inl x), ?_, bind_node _ _ _, fun r => ⟨κ r, rfl, rfl⟩⟩))
    exact (congrArg cut (thrF_node_mk k v κ)).trans (proof_cut_node k v fun r => thrF (κ r))

theorem proof_smul_cut (π : FinPerm 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) : π • cut c = cut (π • c) := by
  refine eq_of_bisim (fun u u' => ∃ c : Tree (thrSigF 𝔸 Fml S).R X,
    u = π • cut c ∧ u' = cut (π • c)) ?_ ⟨c, rfl, rfl⟩
  rintro _ _ ⟨c, rfl, rfl⟩
  rcases proof_thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [cut_bot, smul_bot], by rw [smul_bot, cut_bot]⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨.inl (π • x), ?_, ?_⟩))
    · rw [cut_ret, smul_ret]
      rfl
    · rw [smul_ret, cut_ret]
  · refine Or.inr (Or.inr (Or.inr ⟨⟨k, π • v⟩, fun r => π • cut (κ (π⁻¹ • r)),
      fun r => cut (π • κ (π⁻¹ • r)), ?_, ?_, fun r => ⟨κ (π⁻¹ • r), rfl, rfl⟩⟩))
    · rw [proof_cut_node]
      exact smul_node_mk π k v fun r => cut (κ r)
    · exact (congrArg cut (smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl k) v κ)).trans
        (proof_cut_node k (π • v) _)
  · left
    have e := smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ
    rw [proof_cut_thr, smul_ret]
    show ret (Sum.inr (π • Tree.fs 𝔸 _)) = _
    rw [Tree.smul_fs]
    refine (congrArg (fun t => (ret (Sum.inr (Tree.fs 𝔸 t)) : Tree S.R (End 𝔸 Fml S X))) e).trans ?_
    exact ((congrArg cut e).trans (proof_cut_thr k (π • v) _)).symm

theorem proof_cut_bind [Infinite 𝔸] {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (hc : Supports (↑s : Set 𝔸) c) (d : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    cut (bind c d) = bind (cut c) (cutThen d) := by
  refine eq_of_bisim (fun u u' => ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (s : Finset 𝔸),
    Supports (↑s : Set 𝔸) c ∧ u = cut (bind c d) ∧ u' = bind (cut c) (cutThen d)) ?_
    ⟨c, s, hc, rfl, rfl⟩
  rintro _ _ ⟨c, s, hc, rfl, rfl⟩
  rcases proof_thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [bot_bind, cut_bot], by rw [cut_bot, bot_bind]⟩)
  · left
    rw [ret_bind, cut_ret, ret_bind]
    rfl
  · refine Or.inr (Or.inr (Or.inr ⟨⟨k, v⟩, fun r => cut (bind (κ r) d),
      fun r => bind (cut (κ r)) (cutThen d), ?_, ?_, fun r => ⟨κ r, s ∪ supp r, ?_, rfl, rfl⟩⟩))
    · exact (congrArg cut (bind_node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ d)).trans
        (proof_cut_node k v _)
    · rw [proof_cut_node, bind_node]
    · have hr : Supports (↑(s ∪ supp r) : Set 𝔸) r :=
        supports_mono Finset.subset_union_right (supp_supports r)
      exact supports_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inl k) (κ := κ) hc
        Finset.subset_union_left (r := r) hr
  · left
    have e : bind (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) d =
        node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => bind (κ r) d := bind_node _ _ _
    rw [proof_cut_thr, ret_bind]
    show _ = ret (Sum.inr (Tree.fs 𝔸 (bind (Tree.fs 𝔸 _).1 d)))
    rw [Tree.fs_val hc, e]
    exact proof_cut_thr k v _

theorem proof_cut_dagger [Infinite 𝔸] (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X))
    (hc : ∀ x, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c x)) (x : X) :
    cut (dagger c x) = dagger (fun x => bind (cut (c x)) (cutLoop c)) x := by
  have hfix : ∀ x, cut (dagger c x) =
      bind (bind (cut (c x)) (cutLoop c)) (Sum.elim ret fun x => cut (dagger c x)) := fun x => by
    obtain ⟨s, hs⟩ := hc x
    rw [dagger_fix, proof_cut_bind hs, bind_assoc]
    refine congrArg _ (funext fun e => ?_)
    rcases e with (y | x') | e
    · exact (cut_ret y).trans (ret_bind (Sum.inl (Sum.inl y) : End 𝔸 Fml S Y ⊕ X)
        (Sum.elim ret fun x => cut (dagger c x))).symm
    · exact (ret_bind (Sum.inr x' : End 𝔸 Fml S Y ⊕ X)
        (Sum.elim ret fun x => cut (dagger c x))).symm
    · exact (ret_bind (Sum.inl (Sum.inr (Tree.fs 𝔸 (bind e.1 (Sum.elim ret (dagger c))))) :
        End 𝔸 Fml S Y ⊕ X) (Sum.elim ret fun x => cut (dagger c x))).symm
  have hsil : ∀ {x x' : X}, Silent c x x' →
      Silent (fun x => bind (cut (c x)) (cutLoop c)) x x' := fun h => by
    induction h with
    | refl x => exact Silent.refl x
    | step h _ ih =>
      refine Silent.step ?_ ih
      show bind (cut (c _)) (cutLoop c) = _
      rw [h, cut_ret, ret_bind]
      rfl
  refine eq_dagger_of_fix (H := fun x => cut (dagger c x)) hfix (fun x hb => ?_) x
  by_cases h0 : dagger c x = ⊥
  · show cut (dagger c x) = ⊥
    rw [h0, cut_bot]
  · obtain ⟨x', hs, hne, he⟩ := dagger_ne_bot h0
    rw [dagger_of_silent (hsil hs), dagger_fix] at hb
    have hb' : bind (bind (cut (c x')) (cutLoop c))
        (Sum.elim ret (dagger fun x => bind (cut (c x)) (cutLoop c))) = ⊥ := hb
    clear hb
    show cut (dagger c x) = ⊥
    rw [he, dagger_fix]
    rcases proof_thr_cases (c x') with e | ⟨z, e⟩ | ⟨k, v, κ, e⟩ | ⟨k, v, κ, e⟩
    · rw [e, bot_bind, cut_bot]
    · exfalso
      cases z with
      | inl y =>
        have e1 : bind (cut (c x')) (cutLoop c) = ret (.inl (.inl y)) := by
          rw [e, cut_ret, ret_bind]
          rfl
        rw [e1, ret_bind] at hb'
        exact bot_ne_ret _ hb'.symm
      | inr x'' => exact hne x'' e
    · exfalso
      have e1 : bind (cut (c x')) (cutLoop c) =
          node (⟨k, v⟩ : S.Act) fun r => bind (cut (κ r)) (cutLoop c) := by
        rw [e, proof_cut_node, bind_node]
      rw [e1, bind_node] at hb'
      exact bot_ne_node _ _ hb'.symm
    · exfalso
      have e1 : bind (cut (c x')) (cutLoop c) = ret (.inl (.inr (Tree.fs 𝔸
          (bind (Tree.fs 𝔸 (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)).1
            (Sum.elim ret (dagger c)))))) := by
        rw [e, proof_cut_thr, ret_bind]
        rfl
      rw [e1, ret_bind] at hb'
      exact bot_ne_ret _ hb'.symm

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_supports_ret_iff {s : Set 𝔸} {x : X} :
    Supports s (ret x : Tree S.R X) ↔ Supports s x := by
  constructor
  · intro h π hπ
    have := h π hπ
    rw [smul_ret] at this
    exact ret_inj this
  · intro h π hπ
    rw [smul_ret, h π hπ]

theorem proof_funSupports_cutThen {s : Set 𝔸} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : FunSupports s d) : FunSupports s (cutThen (𝔸 := 𝔸) (Fml := Fml) (S := S) d) :=
  fun π hπ z => by
    have hb : ∀ t : Tree (thrSigF 𝔸 Fml S).R X, π • bind t d = bind (π • t) d := fun t => by
      rw [smul_bind]
      congr 1
      funext x
      rw [hd π hπ, smul_inv_smul]
    cases z with
    | inl x =>
      show π • cut (d x) = cut (d (π • x))
      rw [proof_smul_cut, hd π hπ]
    | inr e =>
      show π • (ret (Sum.inr (Tree.fs 𝔸 (bind e.1 d))) : Tree S.R (End 𝔸 Fml S Y)) =
        ret (Sum.inr (Tree.fs 𝔸 (bind (π • e).1 d)))
      rw [smul_ret, Sum.smul_inr, Tree.smul_fs, hb, FsTree.smul_val]

theorem proof_funSupports_cutLoop [Infinite 𝔸] {s : Set 𝔸}
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s (cutLoop (𝔸 := 𝔸) (Fml := Fml) (S := S) c) := fun π hπ z => by
  have hb : ∀ t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X),
      π • bind t (Sum.elim ret (dagger c)) = bind (π • t) (Sum.elim ret (dagger c)) := fun t => by
    rw [smul_bind]
    congr 1
    funext x
    rw [hc.resume π hπ, smul_inv_smul]
  rcases z with (y | x) | e
  · show π • (ret (Sum.inl (Sum.inl y)) : Tree S.R (End 𝔸 Fml S Y ⊕ X)) =
      ret (Sum.inl (Sum.inl (π • y)))
    rw [smul_ret]
    rfl
  · show π • (ret (Sum.inr x) : Tree S.R (End 𝔸 Fml S Y ⊕ X)) = ret (Sum.inr (π • x))
    rw [smul_ret]
    rfl
  · show π • (ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (bind e.1 (Sum.elim ret (dagger c)))))) :
        Tree S.R (End 𝔸 Fml S Y ⊕ X)) =
      ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (bind (π • e).1 (Sum.elim ret (dagger c))))))
    rw [smul_ret, Sum.smul_inl, Sum.smul_inr, Tree.smul_fs, hb, FsTree.smul_val]

theorem proof_funSupports_cutRound [Infinite 𝔸] {s : Set 𝔸}
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s fun x => bind (cut (c x)) (cutLoop c) := fun π hπ x => by
  show π • bind (cut (c x)) (cutLoop c) = bind (cut (c (π • x))) (cutLoop c)
  rw [smul_bind, proof_smul_cut, hc π hπ]
  congr 1
  funext z
  rw [proof_funSupports_cutLoop hc π hπ, smul_inv_smul]

theorem proof_fs_bind_node {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k₀ : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k₀} {κ : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d)
    (ht : t.1 = node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :
    (Tree.fs 𝔸 (bind t.1 d)).1 =
      node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => bind (κ r) d := by
  obtain ⟨st, hst⟩ := t.2
  have hsb := supports_bind hst hd
  rw [← Finset.coe_union] at hsb
  rw [Tree.fs_val hsb, ht]
  exact bind_node _ _ _

theorem proof_fs_sub_of_fs [Infinite 𝔸] {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : t.1 = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) (r : ThrKind.Ret 𝔸 k) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (κ r) := by
  obtain ⟨st, hst⟩ := t.2
  rw [ht] at hst
  exact ⟨st ∪ supp r, supports_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inr k) hst
    Finset.subset_union_left
    ((supp_supports r).mono (Finset.coe_subset.2 Finset.subset_union_right))⟩

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {Fml : Type u} [Nominal 𝔸 Fml]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type u}
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem AExits.proof_cut_end {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸}
    {T : Tree S.R (Tree.End 𝔸 Fml S X)} {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸}
    {z : Tree.End 𝔸 Fml S X} (e : M.AExits E D₁ T h q B N z h₁ q₁) :
    ∀ {c : Tree (thrSigF 𝔸 Fml S).R X}, Tree.cut c = T →
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) →
      ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, z = Sum.inr t →
        ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
          (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
          t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ := by
  induction e with
  | ret D₁ z h q =>
    rintro c hT ⟨s, hs⟩ t rfl
    rcases Tree.proof_thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.cut_ret] at hT
      cases Tree.ret_inj hT
    · rw [Tree.proof_cut_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
    · rw [Tree.proof_cut_thr] at hT
      obtain rfl := Sum.inr.inj (Tree.ret_inj hT)
      exact ⟨k, v, κ, Tree.fs_val hs⟩
  | @step D₁ T T' h h' w w' h'' q q'' B B' N z hjw hs hjw' hdis _ ih =>
    rintro c hT ⟨s, hsup⟩ t hz
    obtain ⟨a, κ₀, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl⟩ := hs
    rcases Tree.proof_thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k₁, v, κ, rfl⟩ | ⟨k₁, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.cut_ret] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
    · rw [Tree.proof_cut_node] at hT
      obtain rfl := Tree.node_act_inj hT
      obtain rfl := Tree.node_inj hT
      exact ih (c := κ b) rfl ⟨s ∪ supp b,
        Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inl k₁) hsup
          Finset.subset_union_left
          ((supp_supports b).mono (Finset.coe_subset.2 Finset.subset_union_right))⟩ t hz
    · rw [Tree.proof_cut_thr] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
  | @move D₁ T h w h'' q q' q'' B N N' z acc hm hjw hdis hdh _ ih =>
    intro c hT hfs t hz
    exact ih hT hfs t hz

end Machine

end SSA
