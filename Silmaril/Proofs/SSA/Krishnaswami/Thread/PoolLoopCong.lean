module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem proof_rounds_silent {c : X → Tree R (Y ⊕ X)} {x x' : X} (h : Silent c x x') :
    ∃ ℓ : ℕ, ∀ m, rounds c (ℓ + m) x = rounds c m x' := by
  induction h with
  | refl x => exact ⟨0, fun m => by rw [Nat.zero_add]⟩
  | @step x x₁ x' hx _ ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨ℓ + 1, fun m => ?_⟩
    rw [show ℓ + 1 + m = (ℓ + m) + 1 by omega, rounds_succ, hx, ret_bind]
    exact hℓ m

theorem proof_cutOff_succ (c : X → Tree R (Y ⊕ X)) (d : X → Tree R Y) (n : ℕ) (x : X) :
    cutOff c d (n + 1) x = bind (c x) (Sum.elim ret (cutOff c d n)) := by
  show bind (bind (c x) _) _ = _
  rw [bind_assoc]
  congr 1
  funext z
  cases z with
  | inl y => exact ret_bind _ _
  | inr x' => rfl

theorem proof_dagger_norm {c : X → Tree R (Y ⊕ X)} (a : Tree R (Y ⊕ X))
    (h : bind a (Sum.elim ret (dagger c)) ≠ ⊥) :
    ∃ (j : ℕ) (a' : Tree R (Y ⊕ X)), a' ≠ ⊥ ∧ (∀ z, a' ≠ ret (Sum.inr z)) ∧
      bind a' (Sum.elim ret (dagger c)) = bind a (Sum.elim ret (dagger c)) ∧
      ∀ (d : X → Tree R Y) (m : ℕ),
        bind a (Sum.elim ret (cutOff c d (j + m))) = bind a' (Sum.elim ret (cutOff c d m)) := by
  by_cases hr : ∃ x, a = ret (Sum.inr x)
  · obtain ⟨x, rfl⟩ := hr
    rw [ret_bind] at h
    have h' : dagger c x ≠ ⊥ := h
    obtain ⟨x', hs, hterm, heq⟩ := dagger_ne_bot h'
    obtain ⟨ℓ, hℓ⟩ := proof_rounds_silent hs
    refine ⟨ℓ + 1, c x', ?_, hterm, ?_, fun d m => ?_⟩
    · intro e
      apply h'
      rw [heq, dagger_fix, e, bot_bind]
    · rw [ret_bind]
      exact (dagger_fix c x').symm.trans heq.symm
    · rw [ret_bind]
      show cutOff c d (ℓ + 1 + m) x = _
      rw [← proof_cutOff_succ]
      show bind (rounds c (ℓ + 1 + m) x) _ = bind (rounds c (m + 1) x') _
      rw [show ℓ + 1 + m = ℓ + (m + 1) by omega, hℓ]
  · exact ⟨0, a, fun e => h (by rw [e, bot_bind]), fun z e => hr ⟨z, e⟩, rfl,
      fun d m => by rw [Nat.zero_add]⟩

end Tree

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_head_cutGE {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {d : A → Tree (thrSigF 𝔸 Fml S).R Y} {n m : ℕ} {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (ha : a ≠ ⊥) (hr : ∀ z, a ≠ Tree.ret (Sum.inr z)) (hm : n ≤ m) :
    Head (CutGE c d n) InlRel a (Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d m))) := by
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (ha rfl).elim
  · cases x with
    | inl y =>
      rw [Tree.ret_bind]
      exact .ret rfl
    | inr z => exact (hr z rfl).elim
  · rw [Tree.bind_node]
    exact .node fun r => ⟨m, hm, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem PRel.proof_eq_of_empty
    {Rt Rt' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)} {σ τ : Cfg 𝔸 S W Fml Y} (h : PRel Rt InlRel σ₀ σ)
    (h' : PRel Rt' InlRel σ₀ τ) (he : σ.pool.dom = ∅) : τ = σ := by
  have hp : τ.pool = σ.pool := FMap.ext_val (funext fun a => by
    have h0 : σ₀.pool.val a = none := h.pool.none_right
      (FMap.not_mem_dom_iff.1 (by rw [he]; exact Finset.notMem_empty a))
    rw [h.pool.none_left h0, h'.pool.none_left h0])
  have ho : τ.out = σ.out := FMap.ext_val (funext fun a => by
    rcases h.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · rw [e', h'.out.none_left e]
    · obtain ⟨y', ey', hx', hp'⟩ := h'.out.left ex
      have e1 : y'.1 = y.1 := Sum.inl.inj ((show x.1 = Sum.inl y'.1 from hx').symm.trans hx)
      rw [ey, ey']
      exact congrArg some (Prod.ext e1 (hp'.trans hp.symm)))
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := τ
  obtain rfl : T' = T := h'.tbl.trans h.tbl.symm
  obtain rfl : rest' = rest := h'.rest.trans h.rest.symm
  obtain rfl : tok' = tok := h'.tok.trans h.tok.symm
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem Step.proof_ne_bot {σ σ' : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {x : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hx : σ.pool.val s = some (x, p)) : x ≠ ⊥ := by
  rintro rfl
  cases h <;> first
    | exact Tree.bot_ne_node _ _
        (Prod.mk.inj (Option.some.inj (hx.symm.trans (by assumption)))).1
    | exact Tree.bot_ne_ret _
        (Prod.mk.inj (Option.some.inj (hx.symm.trans (by assumption)))).1

variable {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_cut_reach {E : Env 𝔸 W Fml Y} (d : A → Tree (thrSigF 𝔸 Fml S).R Y)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∀ σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A), PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1 →
      ∃ n : ℕ, ∀ τ : Cfg 𝔸 S W Fml Y, PRel (CutGE c d n) InlRel σ₀ τ →
        ∃ (τ' : Cfg 𝔸 S W Fml Y) (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)),
          (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
          PRel (Bnd (Tree.dagger c)) InlRel σ₀' u'.2.1 ∧ PRel (CutGE c d 0) InlRel σ₀' τ' := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro σ₀ hP
    exact ⟨0, fun τ hτ => ⟨τ, σ₀, Sys.Reach.refl _, hP, hτ⟩⟩
  | head htr _ ih =>
    intro σ₀ hP
    rcases htr with hs | ⟨acc, hm⟩
    · -- a step of a thread
      have hs' : EStep M sem E.part _ _ := hs
      cases hs' with
      | @mk D σ σ₁ q s B N z hF hst hd =>
        obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.1 hst.mem_pool
        have hxb : x ≠ ⊥ := hst.proof_ne_bot hx
        obtain ⟨a, ha, hax⟩ := hP.thr' hx
        have hax' : x = Tree.bind a (Sum.elim Tree.ret (Tree.dagger c)) := hax
        -- the thread goes through the rounds that do nothing
        obtain ⟨j, a', ha'b, ha'r, he, hcut⟩ := Tree.proof_dagger_norm (c := c) a (hax' ▸ hxb)
        have hxa' : x = Tree.bind a' (Sum.elim Tree.ret (Tree.dagger c)) := hax'.trans he.symm
        have hP' : PRel (Bnd (Tree.dagger c)) InlRel (σ₀.setThr s a' p) σ := by
          have := hP.setThr s (c := a') (c' := x) (show Bnd (Tree.dagger c) a' x from hxa') p
          rwa [Cfg.setThr_self hx] at this
        have hs₀ : (σ₀.setThr s a' p).pool.val s = some (a', p) := by simp [Cfg.setThr]
        obtain ⟨σ₀₁, hst₀, hR₀⟩ := hst.rel hP'.flip (fun c₁ a₁ p₁ hc₁ ha₁ _ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hc₁))
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs₀.symm.trans ha₁))
          rw [hxa']
          exact (head_bnd _ ha'b ha'r).flip)
        obtain ⟨n₁, hn₁⟩ := ih σ₀₁ hR₀.flip
        refine ⟨j + n₁, fun τ hτ => ?_⟩
        obtain ⟨y, hy, m, hm, rfl⟩ := hτ.thr ha
        have hjm : j ≤ m := (Nat.le_add_right j n₁).trans hm
        have hy' : Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d m)) =
            Tree.bind a' (Sum.elim Tree.ret (Tree.cutOff c d (m - j))) := by
          have := hcut d (m - j)
          rwa [Nat.add_sub_cancel' hjm] at this
        have hτ' : PRel (CutGE c d n₁) InlRel (σ₀.setThr s a' p) τ := by
          have := (hτ.mono (Rt' := CutGE c d n₁) (fun _ _ ⟨m', hm', e⟩ =>
            ⟨m', (Nat.le_add_left n₁ j).trans hm', e⟩) fun _ _ h => h).setThr s (c := a')
              (show CutGE c d n₁ a' _ from ⟨m - j, by omega, hy'⟩) p
          rwa [Cfg.setThr_self hy] at this
        obtain ⟨τ₁, hstτ, hR₁⟩ := hst₀.rel hτ' (fun a₁ y₁ p₁ ha₁ hy₁ _ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs₀.symm.trans ha₁))
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hy.symm.trans hy₁))
          rw [hy']
          exact proof_head_cutGE ha'b ha'r (by omega))
        have hstep : (sys M sem E).step (D, τ, q) (D ∪ N ∪ supp z.1, τ₁, q) :=
          EStep.mk (part := E.part) (hτ.fitsAt (hP.fitsAt_iff.1 hF)) hstτ hd
        obtain ⟨τ', σ₀', hreach, h1, h2⟩ := hn₁ τ₁ hR₁
        exact ⟨τ', σ₀', (Sys.Reach.step hstep).trans hreach, h1, h2⟩
    · -- a move of the environment
      have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') _ _ := hm
      cases hm' with
      | @mk D σ σ₁ q q₁ B N l z hF hmE hmv hfit hd =>
        obtain ⟨l₀, σ₀₁, hm₀, hR₀, hl₀⟩ := hmv.rel hP.flip
        obtain ⟨n₁, hn₁⟩ := ih σ₀₁ hR₀.flip
        refine ⟨n₁, fun τ hτ => ?_⟩
        obtain ⟨l', τ₁, hmτ, hR₁, hl'⟩ := hm₀.rel hτ
        obtain rfl := lrel_inl hl₀ hl'
        have hmove : (sys M sem E).move (D, τ, q) acc (D ∪ N ∪ supp z.1, τ₁, q₁) :=
          EMove.mk (part := E.part) (hτ.fitsAt (hP.fitsAt_iff.1 hF)) hmE hmτ
            (hR₁.fits_iff.2 (hR₀.fits_iff.2 hfit)) hd
        obtain ⟨τ', σ₀', hreach, h1, h2⟩ := hn₁ τ₁ hR₁
        exact ⟨τ', σ₀', (Sys.Reach.move hmove).trans hreach, h1, h2⟩

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_cut_reach_one {E : Env 𝔸 W Fml Y} (d : A → Tree (thrSigF 𝔸 Fml S).R Y) {D D' : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}
    {σ' : Cfg 𝔸 S W Fml Y}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (D', σ', q')) :
    ∃ (n : ℕ) (τ' : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d n a) p o, q) (D', τ', q') ∧
        (σ'.pool.dom = ∅ → τ' = σ') := by
  obtain ⟨n, hn⟩ := proof_cut_reach (c := c) d hr (Cfg.one T t (Tree.ret (Sum.inr a)) p o)
    ⟨rfl, rfl, MRel.single t ⟨show Tree.dagger c a =
      Tree.bind (Tree.ret (Sum.inr a)) (Sum.elim Tree.ret (Tree.dagger c)) from
        (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm, rfl⟩, MRel.empty,
      rfl⟩
  obtain ⟨τ', σ₀', hreach, h1, h2⟩ := hn (Cfg.one T t (Tree.cutOff c d n a) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨n, le_rfl, show Tree.cutOff c d n a =
      Tree.bind (Tree.ret (Sum.inr a)) (Sum.elim Tree.ret (Tree.cutOff c d n)) from
        (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c d n))).symm⟩, rfl⟩, MRel.empty,
      rfl⟩
  exact ⟨n, τ', hreach, fun he => PRel.proof_eq_of_empty h1 h2 he⟩

variable {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

theorem Le.proof_dagger_cutOff (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c')) := hcs'.resume
  have hloop : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
      (x, p') ∈ sumPost Set.univ (J D') →
      M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_ret (Machine.supports_ret_inl.1 hx) trivial
    | inr a' =>
      exact Machine.SafeD.dagger hcs' (Q := fun _ => Set.univ) hc' (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx) hxm
  show Le M sem D (Tree.bind (Tree.rounds c n a) (Sum.elim Tree.ret (Tree.dagger c'))) _ p
  rw [Tree.dagger_rounds c' n a]
  exact Le.bind_left hW hM hE hI hsem hres hsd
    (Le.rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm)
    (Machine.SafeD.bind hres hsd (safeD_rounds hcs hc n hsd ha hm) hloop)
    (Machine.SafeD.bind hres hsd (safeD_rounds hcs' hc' n hsd ha hm) hloop)

theorem proof_showsFin_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have hcut := fun n => Le.proof_dagger_cutOff hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm
  refine ⟨?_, ?_⟩
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := proof_cut_reach_one (Tree.dagger c') hr
    obtain rfl := heq he
    exact (hcut n).shows.ends E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) _ q' ⟨he, D', hr'⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', -⟩ := proof_cut_reach_one (Tree.dagger c') hr
    exact (hcut n).shows.covers E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' ⟨D', τ', hr'⟩

theorem proof_showsFin_dagger_equiv (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Equiv M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p ∧
      ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' a) (Tree.dagger c a) p :=
  ⟨proof_showsFin_dagger hW hM hE hI hsem hJ hcs hcs' hc hc'
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    proof_showsFin_dagger hW hM hE hI hsem hJ hcs' hcs hc' hc
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Pool

end SSA
