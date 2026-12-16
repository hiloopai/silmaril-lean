module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopSpare.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRLoop.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_head_elim_same {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (ha : a ≠ ⊥)
    (hr : ∀ z, a ≠ Tree.ret (Sum.inr z)) (e₁ e₂ : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    Head (fun _ _ => True) Eq (Tree.bind a (Sum.elim Tree.ret e₁))
      (Tree.bind a (Sum.elim Tree.ret e₂)) := by
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (ha rfl).elim
  · cases x with
    | inl y =>
      rw [Tree.ret_bind, Tree.ret_bind]
      exact .ret rfl
    | inr z => exact (hr z rfl).elim
  · rw [Tree.bind_node, Tree.bind_node]
    exact .node fun _ => trivial

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem PRel.proof_same_before
    {Rt Rt' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)} {σ τ : Cfg 𝔸 S W Fml Y} (h : PRel Rt InlRel σ₀ σ)
    (h' : PRel Rt' InlRel σ₀ τ) : PRel (fun _ _ => True) Eq τ σ where
  tbl := h.tbl.trans h'.tbl.symm
  rest := h.rest.trans h'.rest.symm
  pool := fun a => by
    rcases h'.pool a with ⟨e, e'⟩ | ⟨x, y, ex, ey, -, hp⟩
    · exact Or.inl ⟨e', h.pool.none_left e⟩
    · obtain ⟨y', ey', -, hp'⟩ := h.pool.left ex
      exact Or.inr ⟨y, y', ey, ey', trivial, hp'.trans hp.symm⟩
  out := fun a => by
    rcases h'.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · exact Or.inl ⟨e', h.out.none_left e⟩
    · obtain ⟨y', ey', hx', hp'⟩ := h.out.left ex
      exact Or.inr ⟨y, y', ey, ey',
        Sum.inl.inj ((show x.1 = Sum.inl y.1 from hx).symm.trans hx'), hp'.trans hp.symm⟩
  tok := h.tok.trans h'.tok.symm

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_stuck_cut {E : Env 𝔸 W Fml Y} (d : A → Tree (thrSigF 𝔸 Fml S).R Y) {D : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}
    (hs : StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    ∃ n : ℕ, StuckAt M sem E D (Cfg.one T t (Tree.cutOff c d n a) p o) q q' := by
  obtain ⟨D', σ', hr, hne, hdead⟩ := hs
  obtain ⟨n, σ₀', h1, hn⟩ := cut_reach_spare (c := c) d hr
    (Cfg.one T t (Tree.ret (Sum.inr a)) p o)
    ⟨rfl, rfl, MRel.single t ⟨show Tree.dagger c a =
      Tree.bind (Tree.ret (Sum.inr a)) (Sum.elim Tree.ret (Tree.dagger c)) from
        (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm, rfl⟩, MRel.empty,
      rfl⟩
  have h1' : PRel (Bnd (Tree.dagger c)) InlRel σ₀' σ' := h1
  -- the rounds that do nothing, of each thread at the end
  have hex : ∀ s : 𝔸, ∃ j : ℕ, ∀ a₁ p₁, σ₀'.pool.val s = some (a₁, p₁) →
      ∃ a' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A), a' ≠ ⊥ ∧ (∀ z, a' ≠ Tree.ret (Sum.inr z)) ∧
        Tree.bind a' (Sum.elim Tree.ret (Tree.dagger c)) =
          Tree.bind a₁ (Sum.elim Tree.ret (Tree.dagger c)) ∧
        ∀ (d₁ : A → Tree (thrSigF 𝔸 Fml S).R Y) (m : ℕ),
          Tree.bind a₁ (Sum.elim Tree.ret (Tree.cutOff c d₁ (j + m))) =
            Tree.bind a' (Sum.elim Tree.ret (Tree.cutOff c d₁ m)) := by
    intro s
    cases hs₀ : σ₀'.pool.val s with
    | none => exact ⟨0, fun _ _ h => by cases h⟩
    | some e =>
      obtain ⟨a₁, p₁⟩ := e
      obtain ⟨x, hx, hax⟩ := h1'.thr hs₀
      have hxb : Tree.bind a₁ (Sum.elim Tree.ret (Tree.dagger c)) ≠ ⊥ := by
        intro e
        have hxe : x = ⊥ := (show x = Tree.bind a₁ (Sum.elim Tree.ret (Tree.dagger c)) from
          hax).trans e
        exact hdead.1 ⟨s, p₁, hxe ▸ hx⟩
      obtain ⟨j, a', h⟩ := Tree.dagger_norm (c := c) a₁ hxb
      exact ⟨j, fun a₂ p₂ h₂ => by
        cases h₂
        exact ⟨a', h⟩⟩
  choose j hj using hex
  obtain ⟨τ', hreach, h2⟩ := hn (σ₀'.pool.dom.sup j)
    (Cfg.one T t (Tree.cutOff c d (n + σ₀'.pool.dom.sup j) a) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨n + σ₀'.pool.dom.sup j, le_rfl,
      show Tree.cutOff c d (n + σ₀'.pool.dom.sup j) a =
        Tree.bind (Tree.ret (Sum.inr a))
          (Sum.elim Tree.ret (Tree.cutOff c d (n + σ₀'.pool.dom.sup j))) from
        (Tree.ret_bind (Sum.inr a)
          (Sum.elim Tree.ret (Tree.cutOff c d (n + σ₀'.pool.dom.sup j)))).symm⟩, rfl⟩,
      MRel.empty, rfl⟩
  refine ⟨n + σ₀'.pool.dom.sup j, D', τ', hreach, ?_, dead_rel (h1'.proof_same_before h2) ?_ hdead⟩
  · rw [h2.pool.dom_eq, ← h1'.pool.dom_eq]
    exact hne
  · intro s y x p₁ hy hx
    obtain ⟨a₁, ha₁, m, hm, rfl⟩ := h2.thr' hy
    obtain ⟨x', hx', hax⟩ := h1'.thr ha₁
    obtain rfl : x = x' := (Prod.mk.inj (Option.some.inj (hx.symm.trans hx'))).1
    obtain ⟨a', ha'b, ha'r, he, hcut⟩ := hj s a₁ p₁ ha₁
    have hjm : j s ≤ m :=
      (Finset.le_sup (f := j) (FMap.mem_dom_of_eq_some ha₁)).trans hm
    have ey : Tree.bind a₁ (Sum.elim Tree.ret (Tree.cutOff c d m)) =
        Tree.bind a' (Sum.elim Tree.ret (Tree.cutOff c d (m - j s))) := by
      have := hcut d (m - j s)
      rwa [Nat.add_sub_cancel' hjm] at this
    have ex : x = Tree.bind a' (Sum.elim Tree.ret (Tree.dagger c)) :=
      (show x = Tree.bind a₁ (Sum.elim Tree.ret (Tree.dagger c)) from hax).trans he.symm
    rw [ey, ex]
    exact proof_head_elim_same ha'b ha'r _ _

variable {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

theorem LeRet.proof_rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c n a) (Tree.rounds c' n a) p := by
  have huniv : ∀ {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml},
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have hvalid : ∀ {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml},
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
    fun h => h.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  induction n generalizing D a p with
  | zero => exact LeR.refl (hvalid (Machine.safeD_retRev (Machine.supports_ret_inr.2 ha) trivial))
  | succ n ih =>
    have hd := funSupports_round (funSupports_rounds hcs n)
    have hd' := funSupports_round (funSupports_rounds hcs' n)
    -- the rest of a round is safe
    have hk : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
        (x, p') ∈ sumPost Set.univ (J D') →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact Machine.safeD_retRev hx trivial
      | inr a' =>
        exact huniv (safeD_roundsRev hcs hc n (hsd.trans hD) (Machine.supports_ret_inr.1 hx) hxm)
    -- the first round
    have h1 : LeRet M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n)))
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n))) p :=
      LeRet.bind_left hW hM hE hI hsem hd hsd (hle D a p hsd ha hm)
        (hvalid (Machine.SafeDRev.bind hd hsd (hc D a p hsd ha hm) hk))
        (hvalid (Machine.SafeDRev.bind hd hsd (hc' D a p hsd ha hm) hk))
    -- the other rounds
    have h2 : LeRet M sem D
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n)))
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p := by
      refine LeR.bind_right hW hM hE hI hsem
        (Q := fun D => sumPost Set.univ (J D)) (fun D₁ D₂ h e he => ?_)
        (fun _ _ _ => subset_rfl) hd hd' hsd (hc' D a p hsd ha hm) fun D' z p' hD hz hzm => ?_
      · obtain ⟨x, p'⟩ := e
        cases x with
        | inl y => exact trivial
        | inr a' => exact hJ D₁ D₂ h he
      · cases z with
        | inl y => exact LeR.refl (hvalid (Machine.safeD_retRev hz trivial))
        | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    exact h1.trans h2

theorem LeRet.proof_dagger_cutOff (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c')) := hcs'.resume
  have hloop : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
      (x, p') ∈ sumPost Set.univ (J D') →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr a' =>
      exact Machine.SafeDRev.dagger hcs' (Q := fun _ => Set.univ) hc' (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx) hxm
  show LeRet M sem D (Tree.bind (Tree.rounds c n a) (Sum.elim Tree.ret (Tree.dagger c'))) _ p
  rw [Tree.dagger_rounds c' n a]
  exact LeRet.bind_left hW hM hE hI hsem hres hsd
    (LeRet.proof_rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm)
    ((Machine.SafeDRev.bind hres hsd (safeD_roundsRev hcs hc n hsd ha hm) hloop).validRuns
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    ((Machine.SafeDRev.bind hres hsd (safeD_roundsRev hcs' hc' n hsd ha hm) hloop).validRuns
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))

theorem LeRet.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have huniv : ∀ {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml},
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  -- the four clauses, from the congruence of the order of `LeSRev`
  have hL : LeRev M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
    LeRev.dagger hW hM hE hI hsem hJ hcs hcs' hc hc'
      (fun D a p h1 h2 h3 =>
        (hle D a p h1 h2 h3).leS (huniv (hc D a p h1 h2 h3)) (huniv (hc' D a p h1 h2 h3)))
      hsd ha hm
  refine ⟨hL.safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl),
    hL.safe'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl), hL.shows, ?_⟩
  -- the fifth: the stuck run is one of the loop cut off
  intro E _ D₁ q t T o hD hK hSp hF q' hs
  obtain ⟨n, hs'⟩ := proof_stuck_cut (Tree.dagger c') hs
  exact (LeRet.proof_dagger_cutOff hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm).stuck
    E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs'

theorem EquivRet.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      EquivRet M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ⟨LeRet.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc'
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRet.proof_dagger hW hM hE hI hsem hJ hcs' hcs hc' hc
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Pool

end SSA
