module

public import Silmaril.SSA.PoolTraces.Contexts.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms

/-! Prove safety of typed layers for both fillings. Compare them over
a common tail, then use finite cuts to transfer reachability.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong`, `PoolHoles`, `Cut`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Type u} [Nominal 𝔸 A] {J : Inv 𝔸 W Fml X A} {Q : Post 𝔸 W Fml X}
  {Sp : Stops 𝔸 W Fml} {D s : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : A → Tr 𝔸 Fml S (X ⊕ A)} {a : A} {v v' : Tr 𝔸 Fml S (X ⊕ A)}

theorem left (h : Layer M sem J Q Sp D v v' p) : Layer M sem J Q Sp D v v p := by
  induction h with
  | done hx hq => exact .done hx hq
  | next ha hj hd hq hs => exact .next ha hj hd hq hs
  | seq hp hs hb _ _ hk _ _ ih => exact .seq hp hs hb hb (.inl rfl) hk hk ih
  | fork hP hpc hj hs _ _ _ hc hp => exact .fork hP hpc hj hs hs hc hp

theorem right (h : Layer M sem J Q Sp D v v' p) : Layer M sem J Q Sp D v' v' p := by
  induction h with
  | done hx hq => exact .done hx hq
  | next ha hj hd hq hs => exact .next ha hj hd hq hs
  | seq hp hs _ hb _ _ hk _ ih => exact .seq hp hs hb hb (.inl rfl) hk hk ih
  | fork hP hpc hj _ hs _ _ hc hp => exact .fork hP hpc hj hs hs hc hp

theorem weaken {Q' : Post 𝔸 W Fml X} {Sp' : Stops 𝔸 W Fml} {D' : Finset 𝔸}
    (h : Layer M sem J Q Sp D v v' p) (hd : D ⊆ D') (hm : Monotone Sp')
    (hq : ∀ B B', B ⊆ B' → Q B ⊆ Q' B') (hs : ∀ B B', B ⊆ B' → Sp B ⊆ Sp' B') :
    Layer M sem J Q' Sp' D' v v' p := by
  induction h generalizing Q' Sp' D' with
  | done hx hp => exact .done (supports_mono hd hx) (hq _ _ hd hp)
  | next ha hj hd₀ hq₀ hs₀ =>
    exact .next ha hj (hd₀.trans hd) (fun i j hij => (hq₀ i i subset_rfl).trans (hq i j hij))
      (fun i j hij => (hs₀ i i subset_rfl).trans (hs i j hij))
  | seq hP _ hb hb' he hk hk' _ ih =>
    exact .seq hP hm (hb.weaken hd (fun _ _ h => hP h) hs) (hb'.weaken hd (fun _ _ h => hP h) hs)
      (he.imp_right fun h => Le.mono h hd) (hk.mono (Finset.coe_subset.mpr hd))
      (hk'.mono (Finset.coe_subset.mpr hd)) (fun i z r hi hz hr =>
        ih i z r (hd.trans hi) hz hr subset_rfl hm hq hs)
  | fork hP hc hj h₁ h₂ _ _ ic ip =>
    refine .fork hP hc hj (supports_mono hd h₁) (supports_mono hd h₂) ?_ ?_
    · intro a ha pc pp hp he
      exact ic a (fun e => ha (hd e)) pc pp hp he (Finset.insert_subset_insert a hd)
        (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    · intro a ha pc pp pp' hp he he'
      exact ip a (fun e => ha (hd e)) pc pp pp' hp he he' (Finset.insert_subset_insert a hd) hm hq hs

theorem sup (h : Layer M sem J Q Sp D v v' p) : Supports (↑D : Set 𝔸) v := by
  cases h with
  | done hx _ => exact Machine.supports_ret_inl.mpr (Tree.supports_ret_iff.2 hx)
  | next ha _ hd => exact Machine.supports_ret_inr.mpr (Tree.supports_ret_iff.2 (supports_mono hd ha))
  | seq _ _ hb _ _ hk => exact (Tree.supports_bind hb.supports hk).mono (Set.union_subset subset_rfl subset_rfl)
  | fork _ _ _ h₁ => exact h₁

omit [Infinite 𝔸] in
theorem supBind {Z Y : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Y]
    {k : Z → Tr 𝔸 Fml S X} {f : X → Tr 𝔸 Fml S Y}
    (hk : FunSupports (↑D : Set 𝔸) k) (hf : FunSupports (↑D : Set 𝔸) f) :
    FunSupports (↑D : Set 𝔸) (fun z => Tree.bind (k z) f) := by
  intro π hp z
  dsimp only
  rw [Tree.smul_bind, hk π hp]
  congr 1
  funext x
  rw [hf π hp, smul_inv_smul]

/-- Inspect the first observable head after zero or more immediate returns. -/
abbrev preLeft (R : Post 𝔸 W Fml (X ⊕ A)) : Post 𝔸 W Fml X :=
  fun d => {z | (Sum.inl z.1, z.2) ∈ R d}

def Front (J : Inv 𝔸 W Fml X A) (Q : Post 𝔸 W Fml X) (Sp : Stops 𝔸 W Fml)
    (D : Finset 𝔸) (v : Tr 𝔸 Fml S (X ⊕ A)) (p : Part 𝔸 W Fml) :=
  (∃ a Q₀ Sp₀ D₀, v = Tree.ret (.inr a) ∧ J Q₀ Sp₀ D₀ a p ∧ D₀ ⊆ D ∧
      (∀ i j, i ⊆ j → Q₀ i ⊆ Q j) ∧ (∀ i j, i ⊆ j → Sp₀ i ⊆ Sp j)) ∨
  M.SafeDF sem (fun R S₀ D₀ w p₀ => Layer M sem J (preLeft R) S₀ D₀ w w p₀)
    (fun i => {z | Sum.elim (fun x => (x, z.2) ∈ Q i) (fun _ => False) z.1}) Sp D v p

theorem front (h : Layer M sem J Q Sp D v v' p) : Front (M := M) (sem := sem) J Q Sp D v p := by
  induction h with
  | done hx hp =>
    exact .inr (Machine.safeDF_ret (Machine.supports_ret_inl.2 (Tree.supports_ret_iff.2 hx)) hp)
  | next _ hj hd hq hs => exact .inl ⟨_, _, _, _, rfl, hj, hd, hq, hs⟩
  | fork hP hpc hj hs _ hc hp _ _ =>
    exact .inr (Machine.safeDF_fork hs hP hpc hj fun a ha =>
      ⟨left (hc a ha _ _ hpc hj), fun r hr => left (hp a ha _ _ r hpc hj hr)⟩)
  | @seq Z _ Q Sp D p P b b' k k' hm hs hb _ _ hk _ hcont ih =>
    rcases Tree.cases b with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind]
      exact .inr Machine.safeDF_bot
    · rw [Tree.ret_bind]
      exact ih _ x p subset_rfl (Tree.supports_ret_iff.1 hb.supports) (hb.unfold.ret x rfl)
    · have hsup := (Tree.supports_bind hb.supports hk).mono (Set.union_subset subset_rfl subset_rfl)
      rw [Tree.bind_node] at hsup ⊢
      right
      refine hb.unfold.node_map hsup id ?_ ?_
      · intro D' r p' hd hh
        have hk' := hk.mono (Finset.coe_subset.2 hd)
        exact .seq hm hs hh hh (.inl rfl) hk' hk' (fun i z p₀ hi hz hp =>
          left (hcont i z p₀ (hd.trans hi) hz hp))
      · intro D' r p' Qf hd hh
        have hk' := hk.mono (Finset.coe_subset.2 hd)
        exact .seq (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hh hh (.inl rfl)
          hk' hk' (fun _ _ _ _ _ hp => False.elim hp)

theorem continueAt (H : Recursive M sem J s c c') (hm : Monotone Sp)
    (h : Layer M sem J Q Sp D (Tree.ret (.inr a)) v' p) :
    Layer M sem J Q Sp D (c a) (c' a) p := by
  rcases front h with ⟨y, _, _, _, he, hj, hd, hq, hs⟩ | hf
  · obtain rfl := Sum.inr.inj (Tree.ret_inj he)
    exact weaken (H.layer hj) hd hm hq hs
  · exact False.elim (hf.ret _ rfl)

private theorem silent (H : Recursive M sem J s c c') (hm : Monotone Sp)
    {a' : A} (h : Tree.Silent c a a') :
    Layer M sem J Q Sp D (c a) (c' a) p → Layer M sem J Q Sp D (c a') (c' a') p := by
  induction h with
  | refl => exact id
  | step he _ ih => intro hh; rw [he] at hh; exact ih (continueAt H hm hh)

private theorem normalized (H : Recursive M sem J s c c') (hm : Monotone Sp)
    (h : Layer M sem J Q Sp D v v' p) (hn : Tree.bind v (Tree.go c) ≠ ⊥) :
    ∃ w, Layer M sem J Q Sp D w w p ∧ (∀ x, w ≠ Tree.ret (.inr x)) ∧
      Tree.bind v (Tree.go c) = Tree.bind w (Tree.go c) := by
  by_cases hh : ∃ a, v = Tree.ret (.inr a)
  · obtain ⟨a, rfl⟩ := hh
    rw [Tree.go_inr] at hn ⊢
    obtain ⟨x, hx, he, ht⟩ := Tree.dagger_ne_bot hn
    exact ⟨_, left (silent H hm hx (continueAt H hm h)), he, ht.trans (Tree.dagger_fix c x)⟩
  · exact ⟨v, left h, fun x he => hh ⟨x, he⟩, rfl⟩

theorem safeLayer (H : Recursive M sem J s c c') (hm : Monotone Sp) (hd : s ⊆ D)
    (h : Layer M sem J Q Sp D v v' p) : M.SafeD sem Q Sp D (Tree.bind v (Tree.go c)) p := by
  refine ⟨fun Q Sp D u p => ∃ w, Monotone Sp ∧ s ⊆ D ∧ Layer M sem J Q Sp D w w p ∧
    u = Tree.bind w (Tree.go c), ⟨v, hm, hd, left h, rfl⟩, ?_⟩
  rintro Q Sp D _ p ⟨w, hm, hd, h, rfl⟩
  by_cases hb : Tree.bind w (Tree.go c) = ⊥
  · rw [hb]; exact Machine.safeDF_bot
  obtain ⟨v, hv, hn, he⟩ := normalized H hm h hb
  rw [he]
  rcases front hv with ⟨a, _, _, _, ha, _⟩ | hf
  · exact (hn a ha).elim
  rcases Tree.cases v with rfl | ⟨x | a, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind]; exact Machine.safeDF_bot
  · rw [Tree.ret_bind]
    exact Machine.safeDF_ret (Machine.supports_ret_inl.1 hf.sup) (hf.ret _ rfl)
  · exact (hn a rfl).elim
  · have hs := (Tree.supports_bind hf.sup H.supports.resume).mono
      (Set.union_subset subset_rfl (Finset.coe_subset.2 hd))
    rw [Tree.bind_node] at hs ⊢
    exact hf.node_map hs id (fun _ _ _ hD h => ⟨_, hm, hd.trans hD, h, rfl⟩)
      (fun _ _ _ _ hD h => ⟨_, fun _ _ _ => subset_rfl, hd.trans hD, h, rfl⟩)

theorem safe (H : Recursive M sem J s c c') (h : J Q Sp D a p) :
    M.SafeD sem Q Sp D (Tree.dagger c a) p := by
  rw [Tree.dagger_fix]
  exact safeLayer H (H.post h).2 (H.known h) (H.layer h)

variable {f f' : X ⊕ A → Tr 𝔸 Fml S (X ⊕ A)}

theorem extend (h : Layer M sem J Q Sp D v v' p) (hm : Monotone Sp) (hd : s ⊆ D)
    (hf : FunSupports (↑s : Set 𝔸) f) (hf' : FunSupports (↑s : Set 𝔸) f')
    (e : ∀ x, f (.inl x) = Tree.ret (.inl x)) (e' : ∀ x, f' (.inl x) = Tree.ret (.inl x))
    (g : ∀ {Q Sp} {D : Finset 𝔸} {a p}, Supports (↑D : Set 𝔸) a → J Q Sp D a p →
      Layer M sem J Q Sp D (f (.inr a)) (f' (.inr a)) p) :
    Layer M sem J Q Sp D (Tree.bind v f) (Tree.bind v' f') p := by
  induction h with
  | done hx hp =>
    rw [Tree.ret_bind, Tree.ret_bind, e, e']
    exact .done hx hp
  | next ha hj hD hq hs =>
    rw [Tree.ret_bind, Tree.ret_bind]
    exact weaken (g ha hj) hD hm hq hs
  | seq hP hSp hb hb' he hk hk' _ ih =>
    rw [Tree.bind_assoc, Tree.bind_assoc]
    exact .seq hP hSp hb hb' he (supBind hk (hf.mono (Finset.coe_subset.2 hd)))
      (supBind hk' (hf'.mono (Finset.coe_subset.2 hd)))
      fun i z r hi hz hr => ih i z r hi hz hr hm (hd.trans hi)
  | fork hP hpc hj h₁ h₂ _ _ ic ip =>
    have h₁' := (Tree.supports_bind h₁ hf).mono (Set.union_subset subset_rfl (Finset.coe_subset.2 hd))
    have h₂' := (Tree.supports_bind h₂ hf').mono (Set.union_subset subset_rfl (Finset.coe_subset.2 hd))
    rw [Tree.bind_node] at h₁' h₂'
    rw [Tree.bind_node, Tree.bind_node]
    exact .fork hP hpc hj h₁' h₂'
      (fun a ha pc pp hp he =>
        ic a ha pc pp hp he (fun _ _ _ => subset_rfl) (hd.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hp he he' =>
        ip a ha pc pp pp' hp he he' hm (hd.trans (Finset.subset_insert _ _)))

/-- Leave left returns intact and expand each recursive call by n layers. -/
noncomputable def expansion (c : A → Tr 𝔸 Fml S (X ⊕ A)) (n : ℕ) :
    X ⊕ A → Tr 𝔸 Fml S (X ⊕ A) := Sum.elim (fun x => Tree.ret (.inl x)) (Tree.rounds c n)

omit [Infinite 𝔸] in
theorem roundsSup (hc : FunSupports (↑s : Set 𝔸) c) (n : ℕ) :
    FunSupports (↑s : Set 𝔸) (expansion c n) := by
  intro π hp x
  cases x with
  | inl x => exact Tree.smul_ret _ _
  | inr a => exact funSupports_rounds hc n π hp a

theorem stages (H : Recursive M sem J s c c') (n : ℕ)
    (ha : Supports (↑D : Set 𝔸) a) (h : J Q Sp D a p) :
    Layer M sem J Q Sp D (Tree.rounds c n a) (Tree.rounds c' n a) p := by
  induction n generalizing D a Q Sp p with
  | zero => exact .next ha h subset_rfl (fun _ _ e => (H.post h).1 e) (fun _ _ e => (H.post h).2 e)
  | succ n ih =>
    exact extend (H.layer h) (H.post h).2 (H.known h) (roundsSup H.supports n)
      (roundsSup H.supports' n) (fun _ => rfl) (fun _ => rfl) fun hz hj => ih hz hj

theorem recursiveRight (H : Recursive M sem J s c c') : Recursive M sem J s c' c' :=
  ⟨H.supports', H.supports', H.known, H.post, fun h => right (H.layer h)⟩

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
include hW hM hE hI hsem

/-- Substitute a common completed tail in a finite layer. -/
theorem common (H : Recursive M sem J s c c') (h : Layer M sem J Q Sp D v v' p)
    (hm : Monotone Sp) (hd : s ⊆ D) :
    LeS M sem Sp D (Tree.bind v (Tree.go c)) (Tree.bind v' (Tree.go c)) p := by
  have hs₁ := (safeLayer H hm hd h).conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial)
    (fun _ => subset_rfl)
  induction h with
  | done => exact LeS.refl hs₁
  | next => exact LeS.refl hs₁
  | seq hP hSp hb hb' he hk hk' hc ih =>
    rw [Tree.bind_assoc, Tree.bind_assoc]
    have hs := H.supports.resume.mono (Finset.coe_subset.2 hd)
    have hcont := fun i z p' hi hz hp => ih i z p' hi ((Tree.supports_ret_iff (S := thrSigF 𝔸 Fml S)).1 hz) hp hm (hd.trans hi)
      ((safeLayer H hm (hd.trans hi) (hc i z p' hi ((Tree.supports_ret_iff (S := thrSigF 𝔸 Fml S)).1 hz) hp)).conseq
        (fun _ _ _ => trivial) (fun _ => subset_rfl))
    have hl := LeS.bind_right hW hM hE hI hsem (fun _ _ h => hP h) (fun _ _ h => hSp h)
      (supBind hk hs) (supBind hk' hs) subset_rfl hb hcont
    rcases he with rfl | he
    · exact hl
    · exact hl.trans (Le.bind_left_of_safeD hW hM hE hI hsem (supBind hk' hs) subset_rfl he
        hb hb' fun i z p' hi hz hp => (hcont i z p' hi hz hp).safe')
  | fork hP hpc hj hs hs' hc hp ic ip =>
    have hh := right (Layer.fork hP hpc hj hs hs' hc hp)
    have hs₂ := (safeLayer H hm hd hh).conseq (Q' := fun _ => Set.univ)
      (fun _ _ _ => trivial) (fun _ => subset_rfl)
    rw [Tree.bind_node] at hs₁ hs₂
    rw [Tree.bind_node, Tree.bind_node]
    refine LeS.fork hW hM hE hI hsem hs₁ hs₂ ?_ ?_
    · intro a ha pc pp hpc hj
      have hi := hd.trans (Finset.subset_insert a _)
      exact ic a ha pc pp hpc hj (fun _ _ _ => subset_rfl) hi
        ((safeLayer H (fun _ _ _ => subset_rfl) hi (hc a ha pc pp hpc hj)).conseq
          (fun _ _ _ => trivial) (fun _ => subset_rfl))
    · intro a ha pc pp pp' hpc hj he
      have hi := hd.trans (Finset.subset_insert a _)
      exact ip a ha pc pp pp' hpc hj he hm hi
        ((safeLayer H hm hi (hp a ha pc pp pp' hpc hj he)).conseq
          (fun _ _ _ => trivial) (fun _ => subset_rfl))

theorem finiteLayer (H : Recursive M sem J s c c') (ha : Supports (↑D : Set 𝔸) a)
    (hj : J Q Sp D a p) : ShowsFinS M sem Sp D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have hcut (n : ℕ) : LeS M sem Sp D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p := by
    have hl := common hW hM hE hI hsem (recursiveRight H) (stages H n ha hj) (H.post hj).2 (H.known hj)
    rw [Tree.rounds_go] at hl
    exact hl
  constructor
  · rintro E _ D₁ q t T o hd hk ho hf σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := cut_reach_one (Tree.dagger c') hr
    obtain rfl := heq he
    exact (hcut n).shows.ends E D₁ q t T o hd hk ho (fits_one_iff.mp hf) _ q' ⟨he, D', hr'⟩
  · rintro E _ D₁ q t T o hd hk ho hf q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', _⟩ := cut_reach_one (Tree.dagger c') hr
    exact (hcut n).shows.covers E D₁ q t T o hd hk ho (fits_one_iff.mp hf) q' ⟨D', τ', hr'⟩

end SSA.Pool.PoolTraces.Proofs
