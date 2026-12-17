module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackMid.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable (𝔸) in
private def JSub (a b : W) : Prop := ∀ h z : W, Join h a z → ∃ z', Join h b z'

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem JSub.trans {a b c : W} (h1 : JSub 𝔸 a b) (h2 : JSub 𝔸 b c) : JSub 𝔸 a c := fun h z hj => by
  obtain ⟨z', hz'⟩ := h1 h z hj
  exact h2 h z' hz'

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem JSub.frame {a b r ar br : W} (hs : JSub 𝔸 a b) (ha : Join a r ar) (hb : Join b r br) :
    JSub 𝔸 ar br := fun h z hj => by
  obtain ⟨hr, h1, h2⟩ := join_assoc' hj (join_comm ha)
  obtain ⟨z', hz'⟩ := hs hr z h2
  obtain ⟨rb, h3, h4⟩ := join_assoc h1 hz'
  exact ⟨z', (join_func h3 (join_comm hb)) ▸ h4⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
variable (𝔸) in
private theorem join_regrow {a a' b c c' r : W} (h1 : Join a b c) (h2 : Join a' b c') (h3 : Join a r a') :
    Join c r c' := by
  obtain ⟨rb, h4, h5⟩ := join_assoc h3 h2
  obtain ⟨ab, h6, h7⟩ := join_assoc' h5 (join_comm h4)
  exact (join_func h6 h1) ▸ h7

omit [DecidableEq 𝔸] [Infinite 𝔸] in
variable (𝔸) in
private theorem eq_of_join_emp {a b c : W} (h : Join a b c) (hb : b = emp) : c = a :=
  join_func h (hb ▸ join_emp a)

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem hdl_fst (a : 𝔸) (Q : Fml) : (hdl W a Q).1 = emp := rfl

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem cell_fst (ℓ : 𝔸) (c : LCell Fml) : (cell W ℓ c).1 = emp := rfl

private def Lbl.gv : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml
  | .join _ p => p
  | .acquire _ r => r
  | .destroy _ r => r
  | _ => emp

private theorem Lbl.gives {l : SSA.Pool.Lbl 𝔸 W Fml} {u : 𝔸} (hu : u ∈ l.given) :
    (∃ a p, l = .join a p) ∨ (∃ ℓ r, l = .acquire ℓ r) ∨ (∃ ℓ r, l = .destroy ℓ r) := by
  cases l <;> first | exact (Finset.notMem_empty _ hu).elim | simp

private theorem _root_.SSA.Pool.TAct.gv_fst {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hl : (∃ a q, l = .join a q) ∨ (∃ ℓ r, l = .acquire ℓ r) ∨ (∃ ℓ r, l = .destroy ℓ r)) :
    Join p.1 (Lbl.gv l).1 p'.1 := by
  rcases hl with ⟨a, q, rfl⟩ | ⟨ℓ, r, rfl⟩ | ⟨ℓ, r, rfl⟩
  · cases h with
    | join _ _ _ h1 _ h3 =>
      have e := eq_of_join_emp 𝔸 (part_join_iff.1 h1).1 (hdl_fst _ _)
      rw [e]
      exact (part_join_iff.1 h3).1
  · cases h with
    | acquire _ _ _ _ h1 _ h3 h4 =>
      have e1 := eq_of_join_emp 𝔸 (part_join_iff.1 h1).1 (cell_fst _ _)
      have e2 := eq_of_join_emp 𝔸 (part_join_iff.1 h3).1 (cell_fst _ _)
      rw [e1, ← e2]
      exact (part_join_iff.1 h4).1
  · cases h with
    | destroy _ _ _ h1 _ h3 =>
      have e := eq_of_join_emp 𝔸 (part_join_iff.1 h1).1 (cell_fst _ _)
      rw [e]
      exact (part_join_iff.1 h3).1

private theorem _root_.SSA.Pool.EAct.gv_fst {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p')
    (hl : (∃ a q, l = .join a q) ∨ (∃ ℓ r, l = .acquire ℓ r) ∨ (∃ ℓ r, l = .destroy ℓ r)) :
    Join p.1 (Lbl.gv l).1 p'.1 := by
  cases h with
  | node _ h => exact h.gv_fst hl
  | fork => rcases hl with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | stop => rcases hl with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | gone => rcases hl with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem proof_heapOk_inl (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (hpr : PrAt bs x) : HeapOk bs x.shown x := by
  obtain ⟨pre₀, hbs₀, hP⟩ := hpr
  intro pre hbs h z hj
  have e : pre = pre₀ := List.append_cancel_right (hbs.symm.trans hbs₀)
  subst e
  exact LzBack.heap_inl H.valSwap H.ownSupp hI hP h z hj

variable (M sem E own) in
private def BdInv (e₀ : LibSt 𝔸 S W Fml Y E.Q) (p₀ : W) (sL : Finset 𝔸)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  y.env = e₀ ∧
    BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e₀)) y.pool.slots y.prod ∧
    Disjoint (own y.prod.1) y.wait ∧ JSub 𝔸 p₀ y.prod.1 ∧ sL ⊆ y.seen ∧ Disjoint sL y.wait

private theorem BdInv.bind (H : BackHyp M sem E fz own G) {e₀ : LibSt 𝔸 S W Fml Y E.Q} {p₀ : W}
    {sL : Finset 𝔸} (hsL : Supports (↑sL : Set 𝔸) e₀)
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {w u : 𝔸} (hw : w ∈ y.wait)
    (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) y ∧ u ∉ s₀)
    (hJ : BdInv sem M E own e₀ p₀ sL y) :
    BdInv sem M E own e₀ p₀ sL (y.bind w u) := by
  obtain ⟨he, hb, ho, hs, hseen, hwd⟩ := hJ
  have hss := (LzSt.bind_wait_ssub hw hu).1.subset
  obtain ⟨-, hus, -⟩ := LzSt.fresh_of_supp hu
  obtain ⟨s₀, hs₀, hus₀⟩ := hu
  have hs₀prod := (LzSt.supports_iff.1 hs₀).2.1
  have hfixL : ∀ a ∈ sL, FinPerm.swap w u a = a := fun a h =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.1 hwd h (e ▸ hw))
      (fun e => hus (e ▸ hseen h))
  have hβe : FinPerm.swap w u • e₀ = e₀ := hsL _ fun a h => hfixL a h
  have hgL : FinPerm.swap w u • (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e₀ =
      (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e₀ := lib_part_supports hsL _ fun a h => hfixL a h
  have hfst : (y.bind w u).prod.1 = FinPerm.swap w u • y.prod.1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hwd.mono_right hss⟩
  · show FinPerm.swap w u • y.env = e₀
    rw [he, hβe]
  · have h := Cfg.prod_smul (FinPerm.swap w u) hb
    rw [← Cfg.slots_smul, hgL] at h
    exact h
  · rw [hfst, H.ownEq, Finset.disjoint_left]
    intro a ha haw
    rw [FinPerm.mem_map] at ha
    have haw' : a ∈ (y.wait.map (FinPerm.swap w u).toEmbedding).erase u := haw
    rw [Finset.mem_erase, FinPerm.mem_map] at haw'
    exact Finset.disjoint_left.1 ho ha haw'.2
  · rw [hfst]
    refine hs.trans fun h z hj => H.valSwap h y.prod.1 z _ hj fun a ha => ?_
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.1 ho ha (e ▸ hw))
      (fun e => hus₀ (e ▸ supp_fst_subset_part hs₀prod (H.ownSupp _ ha)))
  · intro a h
    show a ∈ y.seen.map (FinPerm.swap w u).toEmbedding
    rw [FinPerm.mem_map, FinPerm.swap_inv, hfixL a h]
    exact hseen h

private theorem BdInv.of_bd (H : BackHyp M sem E fz own G) {e₀ : LibSt 𝔸 S W Fml Y E.Q} {p₀ : W}
    {sL : Finset 𝔸} (hsL : Supports (↑sL : Set 𝔸) e₀) {l : MvLbl 𝔸 W Fml Z}
    {x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hbd : LzBd x l y)
    (hJ : BdInv sem M E own e₀ p₀ sL x) : BdInv sem M E own e₀ p₀ sL y := by
  induction hbd with
  | one hw _ hu _ => exact BdInv.bind H hsL hw hu hJ
  | more _ hw _ hu ih => exact BdInv.bind H hsL hw hu ih

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem _root_.SSA.Pool.BsEnv.node_prod {X : Type u} [Nominal 𝔸 X] {E₁ : SSA.Pool.Env 𝔸 W Fml X}
    {a b : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E₁.Q} {B N : Finset 𝔸} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {acc : Bool}
    (h : BsEnv sem E₁ a B N (.node l) acc b) :
    MvOk sem (E₁.part a.2.2) (.node l : MvLbl 𝔸 W Fml X) (E₁.part b.2.2) ∧
      BigJoin (a.1.part (E₁.part b.2.2)) a.1.slots b.2.1 := by
  cases h with
  | env _ _ hok hbj => exact ⟨hok, hbj⟩

private theorem LzThr.gv_prod {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {y x₁ : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (hT : LzThr M sem E₁ G Rs y B N (.node l) x₁)
    (hb : BigJoin (y.pool.part (E₁.part y.env)) y.pool.slots y.prod)
    (hl : (∃ a q, l = .join a q) ∨ (∃ ℓ r, l = .acquire ℓ r) ∨ (∃ ℓ r, l = .destroy ℓ r)) :
    Join y.prod.1 (Lbl.gv l).1 x₁.prod.1 := by
  cases hT with
  | out hrel hst _ _ _ hbj =>
    cases hrel
    cases hst with
    | node hs _ hact =>
      obtain ⟨R, h1, h2⟩ := side_setThr hb hs hbj
      exact join_regrow 𝔸 (part_join_iff.1 h1).1 (part_join_iff.1 h2).1 (hact.gv_fst hl)
    | _ => rcases hl with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem LzPub.not_gv {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {y x₁ : LzSt 𝔸 S W Fml Y E₁.Q} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (hP : LzPub (Z := Z) sem E₁ y (.node l) x₁)
    (hl : (∃ a q, l = .join a q) ∨ (∃ ℓ r, l = .acquire ℓ r) ∨ (∃ ℓ r, l = .destroy ℓ r)) :
    False := by
  cases hP <;> rcases hl with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem proof_heapOk_mid (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {z g' : Part 𝔸 W Fml} {x y₀ x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env))
    (_hDσ : Supports (↑D : Set 𝔸) σ) (_hDx : Supports (↑D : Set 𝔸) x)
    (_hfit : FitsAt sem σ x.shown z) (hbd : LzBd x l y₀)
    (hmv : (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun _ => False).move y₀ B N l acc x₁)
    (hok : MvOk sem x.shown l g') (hmove : Move sem σ x.shown l σ₁ g') (hfit₁ : Fits sem σ₁ g')
    (_hd : Disjoint B (D ∪ supp z.1)) (hout : σ.out = FMap.empty) (hout₁ : σ₁.out = FMap.empty)
    (hpr : PrAt bs x₁)
    (hI₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)
      (E.part x₁.env.env))
    (_hsh : g'.2 = x₁.shown.2) :
    HeapOk bs g' x₁ := by
  intro pre₁ hbs₁ h z₀ hj
  -- the name given
  have hgiv : ∃ u, u ∈ l.given := by
    cases hbd with
    | one _ hu _ _ => exact ⟨_, hu⟩
    | more _ _ hu _ => exact ⟨_, hu⟩
  obtain ⟨u, hu⟩ := hgiv
  -- the label is a node: not a result, since the outbox is empty
  obtain ⟨l', rfl⟩ : ∃ l', l = .node l' := by
    cases l with
    | quiet => exact (Finset.notMem_empty _ hu).elim
    | node l' => exact ⟨l', rfl⟩
    | cont t zz p o =>
      cases hmove with
      | cont ho _ _ =>
        rw [hout] at ho
        simp at ho
  have hl := Lbl.gives (show u ∈ l'.given from hu)
  -- the part shown grows by the part given
  have hA : Join x.prod.1 (Lbl.gv l').1 g'.1 := by
    obtain ⟨T, T', hact⟩ := hok
    exact hact.gv_fst hl
  -- the state bound
  obtain ⟨sL, -, hsL, hsLseen, hsLw⟩ := hI.libFix
  obtain ⟨he, hb, -, hsub, -, -⟩ := BdInv.of_bd H hsL hbd
    ⟨rfl, hI.prodOk, hI.noOwn, fun h z hj => ⟨z, hj⟩, hsLseen, hsLw⟩
  -- the lazy side grows by the part given
  have hC : Join y₀.prod.1 (Lbl.gv l').1 x₁.prod.1 := by
    obtain ⟨hm, -, -⟩ := hmv
    rcases hm with ⟨hT, -, -⟩ | ⟨hP, -⟩ | ⟨l₀, hrel, hbe, -⟩
    · rw [← he] at hb
      exact LzThr.gv_prod (E₁ := SSA.SC.Pool.Env.liberal M sem E fun _ => False) (y := y₀) hT hb hl
    · exact (LzPub.not_gv (E₁ := SSA.SC.Pool.Env.liberal M sem E fun _ => False) hP hl).elim
    · cases hrel
      obtain ⟨⟨T, T', hact⟩, hbj⟩ := BsEnv.node_prod hbe
      dsimp only at hact hbj
      rw [he] at hact
      obtain ⟨R, hR, hgR⟩ := Cfg.take_env hb
      obtain ⟨R', hR', hgR'⟩ := Cfg.take_env hbj
      obtain rfl := (Cfg.env_others (g' := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) hR').func hR
      exact join_regrow 𝔸 (part_join_iff.1 hgR).1 (part_join_iff.1 hgR').1 (hact.gv_fst hl)
  obtain ⟨z₁, hz₁⟩ := hsub.frame hA hC h z₀ hj
  exact proof_heapOk_inl H hI₁ hpr pre₁ hbs₁ h z₁ hz₁

end

end SSA.V292a0645.SC.Pool
