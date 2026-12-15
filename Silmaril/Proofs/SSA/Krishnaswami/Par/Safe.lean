module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Safe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Alg

variable {W : Type*} [SepAlg W]

theorem SepAlg.proof_join_part {h₁ h₂ k s ks g w : W} (hj : Join h₁ h₂ k) (hs : Join k s ks)
    (hg : Join ks g w) : ∃ hs₁ g₁, Join h₁ s hs₁ ∧ Join h₂ g g₁ ∧ Join hs₁ g₁ w := by
  obtain ⟨x, hx, hx'⟩ := join_assoc hj hs
  obtain ⟨hs₁, h1, h2⟩ := join_assoc' hx' (join_comm hx)
  obtain ⟨g₁, h3, h4⟩ := join_assoc h2 hg
  exact ⟨hs₁, g₁, h1, h3, h4⟩

theorem SepAlg.proof_join_unpart {h₁ h₂ s hs₁ g g₁ w : W} (hs : Join h₁ s hs₁) (hg : Join h₂ g g₁)
    (hw : Join hs₁ g₁ w) : ∃ k ks, Join h₁ h₂ k ∧ Join k s ks ∧ Join ks g w := by
  obtain ⟨x, hx, hx'⟩ := join_assoc' hw hg
  obtain ⟨y, hy, hy'⟩ := join_assoc hs hx
  obtain ⟨k, hk, hk'⟩ := join_assoc' hy' (join_comm hy)
  exact ⟨k, x, hk, hk', hx'⟩

end Alg

theorem proof_supports_mono {𝔸 : Type*} {α : Type*} [MulAction (FinPerm 𝔸) α] {s t : Finset 𝔸}
    (h : s ⊆ t) {x : α} (hs : Supports (↑s : Set 𝔸) x) : Supports (↑t : Set 𝔸) x :=
  fun π hπ => hs π fun a ha => hπ a (Finset.mem_coe.2 (h (Finset.mem_coe.1 ha)))

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

section Basic

variable {I : Set W} {Q Q' : Finset 𝔸 → Set (X × W)} {D D' : Finset 𝔸} {c : Tree S.R X} {h : W}

theorem SafeF.proof_mono {R R' : Finset 𝔸 → Tree S.R X → W → Prop}
    (hR : ∀ D c h, R D c h → R' D c h) (hF : M.SafeF I Q R D c h) : M.SafeF I Q R' D c h := by
  obtain ⟨hs, hret, hstep⟩ := hF
  refine ⟨hs, hret, fun s hs' g w hsI hj hg => ?_⟩
  obtain ⟨hnf, hst⟩ := hstep s hs' g w hsI hj hg
  refine ⟨hnf, fun B N c' w' hs₁ hd => ?_⟩
  obtain ⟨h', s', hs'', hI', hj', hg', hr⟩ := hst B N c' w' hs₁ hd
  exact ⟨h', s', hs'', hI', hj', hg', hR _ _ _ hr⟩

theorem Safe.proof_unfold (hs : M.Safe I D c h Q) :
    M.SafeF I Q (fun D c h => M.Safe I D c h Q) D c h := by
  obtain ⟨R, hR, hstep⟩ := hs
  exact (hstep D c h hR).proof_mono fun D c h hr => ⟨R, hr, hstep⟩

theorem Safe.proof_supports (hs : M.Safe I D c h Q) : Supports (↑D : Set 𝔸) c := hs.proof_unfold.1

theorem Safe.proof_ret_mem {x : X} (hs : M.Safe I D (Tree.ret x) h Q) : (x, h) ∈ Q D :=
  hs.proof_unfold.2.1 x rfl

theorem Safe.proof_mono (hQ : Monotone Q) (hs : M.Safe I D c h Q) (hD : D ⊆ D') :
    M.Safe I D' c h Q := by
  refine ⟨fun D' c h => ∃ D, D ⊆ D' ∧ M.Safe I D c h Q, ⟨D, hD, hs⟩, ?_⟩
  rintro D' c h ⟨D, hD, hs⟩
  obtain ⟨hsup, hret, hstep⟩ := hs.proof_unfold
  refine ⟨proof_supports_mono hD hsup, fun x e => hQ hD (hret x e), fun s hs' g w hsI hj hg => ?_⟩
  obtain ⟨hnf, hst⟩ := hstep s hs' g w hsI hj hg
  refine ⟨hnf, fun B N c' w' hs₁ hd => ?_⟩
  obtain ⟨h', s', hs'', hI', hj', hg', hr⟩ := hst B N c' w' hs₁ (hd.mono_right hD)
  exact ⟨h', s', hs'', hI', hj', hg', _,
    Finset.union_subset_union_left (Finset.union_subset_union_left hD), hr⟩

theorem proof_safeF_bot (I : Set W) (Q : Finset 𝔸 → Set (X × W)) (R : Finset 𝔸 → Tree S.R X → W → Prop)
    (D : Finset 𝔸) (h : W) : M.SafeF I Q R D (⊥ : Tree S.R X) h :=
  ⟨fun π _ => Tree.smul_bot π, fun x e => (Tree.bot_ne_ret x e).elim, fun _ _ _ _ _ _ _ =>
    ⟨fun a κ e => (Tree.bot_ne_node a κ e).elim,
      fun _ _ _ _ hst _ => (M.not_step_bot hst.step).elim⟩⟩

theorem proof_safeF_ret {R : Finset 𝔸 → Tree S.R X → W → Prop} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) (hm : (x, h) ∈ Q D) :
    M.SafeF I Q R D (Tree.ret x) h :=
  ⟨hx, fun _ e => Tree.ret_inj e ▸ hm, fun _ _ _ _ _ _ _ =>
    ⟨fun a κ e => (Tree.ret_ne_node x a κ e).elim,
      fun _ _ _ _ hst _ => (M.not_step_ret hst.step).elim⟩⟩

theorem proof_safe_ret {x : X} (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X))
    (hm : (x, h) ∈ Q D) : M.Safe I D (Tree.ret x) h Q := by
  refine ⟨fun D c h => Supports (↑D : Set 𝔸) c ∧ c = Tree.ret x ∧ (x, h) ∈ Q D, ⟨hx, rfl, hm⟩, ?_⟩
  rintro D c h ⟨hs, rfl, hm⟩
  exact proof_safeF_ret hs hm

end Basic

section Runs

variable {I : Set W} {Q : Set (X × W)}

theorem Safe.proof_exitsAv {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (hex : M.ExitsAv D c w B x w') :
    ∀ {h s hs g : W}, M.Safe I D c h (fun _ => Q) → s ∈ I → Join h s hs → Join hs g w →
      ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w' ∧ (x, h') ∈ Q := by
  induction hex with
  | ret D x w =>
    intro h s hs g hsafe hsI hj hg
    exact ⟨h, s, hs, hsI, hj, hg, hsafe.proof_ret_mem⟩
  | step hst hd _ ih =>
    intro h s hs g hsafe hsI hj hg
    obtain ⟨h', s', hs', hI', hj', hg', hr⟩ :=
      (hsafe.proof_unfold.2.2 s hs g _ hsI hj hg).2 _ _ _ _ hst hd
    exact ih hr hI' hj' hg'

theorem Safe.proof_reachesAv {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c c' : Tree S.R X}
    {w w' : W} (hr : M.ReachesAv D c w c' w') :
    ∀ {h s hs g : W}, M.Safe I D c h Q → s ∈ I → Join h s hs → Join hs g w →
      ∃ D' h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w' ∧ M.Safe I D' c' h' Q := by
  induction hr with
  | refl D c w =>
    intro h s hs g hsafe hsI hj hg
    exact ⟨D, h, s, hs, hsI, hj, hg, hsafe⟩
  | step hst hd _ ih =>
    intro h s hs g hsafe hsI hj hg
    obtain ⟨h', s', hs', hI', hj', hg', hr⟩ :=
      (hsafe.proof_unfold.2.2 s hs g _ hsI hj hg).2 _ _ _ _ hst hd
    exact ih hr hI' hj' hg'

theorem Safe.proof_not_faults (hE : M.Equivariant) {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸}
    {c : Tree S.R X} {h s hs g w : W}
    (hsafe : M.Safe I D c h Q) (hsI : s ∈ I) (hj : Join h s hs) (hg : Join hs g w) :
    ¬ M.Faults c w := by
  intro hf
  obtain ⟨c', w', a, κ, hr, rfl, hnone⟩ :=
    Halts.avoiding hE (P := fun a w => M.step a w = none) (fun π a w h => hE.fault π a w h)
      ((faults_iff_halts M _ _).1 hf) D
  obtain ⟨D', h', s', hs', hI', hj', hg', hsafe'⟩ := hsafe.proof_reachesAv hr hsI hj hg
  exact (hsafe'.proof_unfold.2.2 s' hs' g w' hI' hj' hg').1 a κ rfl hnone

theorem Safe.proof_triple (hE : M.Equivariant) {sI sQ : Finset 𝔸} (hI : Supports (↑sI : Set 𝔸) I)
    (hQ : Supports (↑sQ : Set 𝔸) Q) {P : Set W} {c : Tree S.R X}
    (H : ∀ h ∈ P, ∃ D, M.Safe I D c h (fun _ => Q)) : M.Triple c (star P I) (starPost Q I) := by
  rintro k ⟨h, s, hh, hsI, hj⟩ g w hg
  obtain ⟨D, hsafe⟩ := H h hh
  refine ⟨hsafe.proof_not_faults hE hsI hj hg, fun B x w' hex => ?_⟩
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := hex.avoiding hE (D ∪ (supp g ∪ (sQ ∪ sI)))
  obtain ⟨h', s', hs', hI', hj', hg', hm⟩ :=
    Safe.proof_exitsAv (hav.mono Finset.subset_union_left) hsafe hsI hj hg
  have hdis := hav.disjoint
  refine ⟨B₁, x₁, hs', w₁, heq,
    hdis.mono_right (Finset.subset_union_left.trans Finset.subset_union_right),
    ⟨sQ ∪ sI, ?_, hdis.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩,
    hg', h', s', hm, hI', hj'⟩
  rw [Finset.coe_union]
  exact supports_starPost hQ hI

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_supports_emp : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) ({emp} : Set W) :=
  supports_set fun π _ p hp => by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp]
    exact NomSepAlg.smul_emp π

theorem Safe.proof_triple₀ (hE : M.Equivariant) {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    {P : Set W} {c : Tree S.R X} (H : ∀ h ∈ P, ∃ D, M.Safe {emp} D c h (fun _ => Q)) :
    M.Triple c P Q := by
  have hQ' : Supports (↑(sQ ∪ ∅) : Set 𝔸) (starPost Q ({emp} : Set W)) := by
    rw [Finset.coe_union]
    exact supports_starPost hQ proof_supports_emp
  refine Triple.conseq hE hQ' hQ (Safe.proof_triple hE proof_supports_emp hQ H)
    (fun h hh => ⟨h, emp, hh, rfl, join_emp h⟩) ?_
  rintro ⟨x, k⟩ ⟨h, f, hm, rfl, hj⟩
  obtain rfl : h = k := join_func (join_emp h) hj
  exact hm

end Runs

section Bridge

variable {Q : Set (X × W)}

theorem PersInv.proof_toSafe {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} (hc : J c h) (hs : Supports (↑D : Set 𝔸) c)
    (hex : ∀ B x h', M.Exits c h B x h' → Disjoint B D → (x, h') ∈ Q) :
    M.Safe {emp} D c h (fun _ => Q) := by
  refine ⟨fun D c h => J c h ∧ Supports (↑D : Set 𝔸) c ∧
    ∀ B x h', M.Exits c h B x h' → Disjoint B D → (x, h') ∈ Q, ⟨hc, hs, hex⟩, ?_⟩
  rintro D c h ⟨hc, hs, hex⟩
  refine ⟨hs, fun x e => ?_, ?_⟩
  · subst e
    exact hex ∅ x h (Exits.ret x h) (Finset.disjoint_empty_left _)
  · rintro s hs' g w rfl hj hg
    obtain rfl := join_func hj (join_emp h)
    refine ⟨fun a κ e => hJ.safe hc hg e, fun B N c' w' hst hd => ?_⟩
    obtain ⟨h', hj', hc'⟩ := hJ.frame hc hg hst.step
    refine ⟨h', emp, h', rfl, join_emp h', hj', hc', proof_supports_mono ?_ (hst.supports hs),
      fun B' x h'' hex' hd' => ?_⟩
    · exact Finset.union_subset_union_left Finset.subset_union_left
    · exact hex (B ∪ B') x h'' (Exits.step (hJ.step_alone hc hg hst.step hj') hex')
        (Finset.disjoint_union_left.2 ⟨hd, hd'.mono_right
          (Finset.subset_union_left.trans Finset.subset_union_left)⟩)

theorem Triple.proof_safe_of_persInv {J : Tree S.R X → W → Prop} (hJ : M.PersInv J)
    {c : Tree S.R X} {P : Set W} (hT : M.Triple c P Q) {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ⊆ D) {h : W} (hh : h ∈ P) (hc : J c h) : M.Safe {emp} D c h (fun _ => Q) :=
  hJ.proof_toSafe hc hs fun B x h' hex hB => by
    obtain ⟨h₁, hj, hm⟩ := hT.exits hQ hh (join_emp h) hex
      (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hB.mono_right hsQ)
    exact join_func (join_emp h₁) hj ▸ hm

end Bridge

theorem Safe.proof_bind {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} {Q' : Finset 𝔸 → Set (Y × W)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : M.Safe I D c h Q)
    (hk : ∀ D' x h', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree S.R X) →
      (x, h') ∈ Q D' → M.Safe I D' (d x) h' Q') : M.Safe I D (Tree.bind c d) h Q' := by
  refine ⟨fun D' t k => M.Safe I D' t k Q' ∨
    ∃ c, t = Tree.bind c d ∧ D ⊆ D' ∧ M.Safe I D' c k Q, Or.inr ⟨c, rfl, subset_rfl, hc⟩, ?_⟩
  rintro D' t k (hs | ⟨c, rfl, hDD, hc⟩)
  · exact hs.proof_unfold.proof_mono fun _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind]
      exact proof_safeF_bot _ _ _ _ _
    · rw [Tree.ret_bind]
      exact (hk D' x k hDD hc.proof_supports hc.proof_ret_mem).proof_unfold.proof_mono fun _ _ _ h => Or.inl h
    · obtain ⟨hsup, -, hstep⟩ := hc.proof_unfold
      refine ⟨?_, fun y e => ?_, fun s hs g w hsI hj hg => ?_⟩
      · have := Tree.supports_bind hsup hd
        rw [← Finset.coe_union] at this
        exact proof_supports_mono (Finset.union_subset subset_rfl (hsd.trans hDD)) this
      · rw [Tree.bind_node] at e
        exact (Tree.ret_ne_node y _ _ e.symm).elim
      · obtain ⟨hnf, hst⟩ := hstep s hs g w hsI hj hg
        refine ⟨fun a' κ' e => ?_, fun B N c' w' hs₁ hB => ?_⟩
        · rw [Tree.bind_node] at e
          obtain rfl := Tree.node_act_inj e
          exact hnf a κ rfl
        · obtain ⟨b, rfl, hs₂⟩ := StepN.of_bind_node hsup hs₁ hB
          obtain ⟨h', s', hs', hI', hj', hg', hr⟩ := hst B N _ w' hs₂ hB
          exact ⟨h', s', hs', hI', hj', hg', Or.inr ⟨κ b, rfl,
            hDD.trans (Finset.subset_union_left.trans Finset.subset_union_left), hr⟩⟩

section Loop

omit [Infinite 𝔸] in
theorem proof_supports_ret_inr {D : Finset 𝔸} {x : X} :
    Supports (↑D : Set 𝔸) (Tree.ret (Sum.inr x) : Tree S.R (Y ⊕ X)) ↔
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) := by
  constructor
  · intro h π hπ
    have := h π hπ
    rw [Tree.smul_ret, Sum.smul_inr] at this
    rw [Tree.smul_ret, Sum.inr.inj (Tree.ret_inj this)]
  · intro h π hπ
    have := h π hπ
    rw [Tree.smul_ret] at this
    rw [Tree.smul_ret, Sum.smul_inr, Tree.ret_inj this]

omit [Infinite 𝔸] in
theorem proof_supports_ret_inl {D : Finset 𝔸} {y : Y} :
    Supports (↑D : Set 𝔸) (Tree.ret (Sum.inl y) : Tree S.R (Y ⊕ X)) ↔
      Supports (↑D : Set 𝔸) (Tree.ret y : Tree S.R Y) := by
  constructor
  · intro h π hπ
    have := h π hπ
    rw [Tree.smul_ret, Sum.smul_inl] at this
    rw [Tree.smul_ret, Sum.inl.inj (Tree.ret_inj this)]
  · intro h π hπ
    have := h π hπ
    rw [Tree.smul_ret] at this
    rw [Tree.smul_ret, Sum.smul_inl, Tree.ret_inj this]

theorem Safe.proof_dagger {I : Set W} {c : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × W)}
    {J : Finset 𝔸 → Set (X × W)}
    (hc : ∀ D x h, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) → (x, h) ∈ J D →
      M.Safe I D (c x) h fun D => sumPost (Q D) (J D))
    {D : Finset 𝔸} {x : X} {h : W} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) (hm : (x, h) ∈ J D) :
    M.Safe I D (Tree.dagger c x) h Q := by
  let res : Tree S.R (Y ⊕ X) → Tree S.R Y := fun e =>
    Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))
  let R : Finset 𝔸 → Tree S.R Y → W → Prop := fun D t k =>
    ∃ e, t = res e ∧ sc ⊆ D ∧ M.Safe I D e k fun D => sumPost (Q D) (J D)
  have hres : FunSupports (↑sc : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c)) := hcs.resume
  -- a round that does not go back to the loop at once
  have aux : ∀ D e k, sc ⊆ D → M.Safe I D e k (fun D => sumPost (Q D) (J D)) →
      (∀ x', e ≠ Tree.ret (Sum.inr x')) → M.SafeF I Q R D (res e) k := by
    intro D e k hscD he hne
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show M.SafeF I Q R D (Tree.bind ⊥ _) k
      rw [Tree.bot_bind]
      exact proof_safeF_bot _ _ _ _ _
    · cases z with
      | inl y =>
        show M.SafeF I Q R D (Tree.bind (Tree.ret (Sum.inl y)) _) k
        rw [Tree.ret_bind]
        exact proof_safeF_ret (proof_supports_ret_inl.1 he.proof_supports) he.proof_ret_mem
      | inr x' => exact (hne x' rfl).elim
    · obtain ⟨hsup, -, hstep⟩ := he.proof_unfold
      refine ⟨?_, fun y e => ?_, fun s hs g w hsI hj hg => ?_⟩
      · have := Tree.supports_bind hsup hres
        rw [← Finset.coe_union] at this
        exact proof_supports_mono (Finset.union_subset subset_rfl hscD) this
      · have e' : Tree.bind (Tree.node a κ) (Sum.elim Tree.ret (Tree.dagger c)) = Tree.ret y := e
        rw [Tree.bind_node] at e'
        exact (Tree.ret_ne_node y _ _ e'.symm).elim
      · obtain ⟨hnf, hst⟩ := hstep s hs g w hsI hj hg
        refine ⟨fun a' κ' e => ?_, fun B N c' w' hs₁ hB => ?_⟩
        · have e' : Tree.bind (Tree.node a κ) _ = Tree.node a' κ' := e
          rw [Tree.bind_node] at e'
          obtain rfl := Tree.node_act_inj e'
          exact hnf a κ rfl
        · obtain ⟨b, rfl, hs₂⟩ := StepN.of_bind_node hsup hs₁ hB
          obtain ⟨h', s', hs', hI', hj', hg', hr⟩ := hst B N _ w' hs₂ hB
          exact ⟨h', s', hs', hI', hj', hg', κ b, rfl,
            hscD.trans (Finset.subset_union_left.trans Finset.subset_union_left), hr⟩
  refine ⟨R, ⟨Tree.ret (Sum.inr x),
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm, hsc,
    proof_safe_ret (proof_supports_ret_inr.2 hx) hm⟩, ?_⟩
  rintro D t k ⟨e, rfl, hscD, he⟩
  by_cases hne : ∀ x', e ≠ Tree.ret (Sum.inr x')
  · exact aux D e k hscD he hne
  · obtain ⟨x', rfl⟩ : ∃ x', e = Tree.ret (Sum.inr x') := by
      by_contra hcon
      exact hne fun x' e' => hcon ⟨x', e'⟩
    have e0 : res (Tree.ret (Sum.inr x')) = Tree.dagger c x' := Tree.ret_bind _ _
    by_cases hb : Tree.dagger c x' = ⊥
    · rw [e0, hb]
      exact proof_safeF_bot _ _ _ _ _
    · obtain ⟨x'', hsil, hnr, heq⟩ := Tree.dagger_ne_bot hb
      have hinv : ∀ {x₁ x₂ : X}, Tree.Silent c x₁ x₂ →
          Supports (↑D : Set 𝔸) (Tree.ret x₁ : Tree S.R X) → (x₁, k) ∈ J D →
          Supports (↑D : Set 𝔸) (Tree.ret x₂ : Tree S.R X) ∧ (x₂, k) ∈ J D := by
        intro x₁ x₂ hs
        induction hs with
        | refl x => exact fun h1 h2 => ⟨h1, h2⟩
        | step h1 _ ih =>
          intro hs1 hm1
          have := hc D _ k hscD hs1 hm1
          rw [h1] at this
          exact ih (proof_supports_ret_inr.1 this.proof_supports) this.proof_ret_mem
      obtain ⟨hx'', hm''⟩ := hinv hsil (proof_supports_ret_inr.1 he.proof_supports) he.proof_ret_mem
      rw [e0, heq, Tree.dagger_fix]
      exact aux D (c x'') k hscD (hc D x'' k hscD hx'' hm'') hnr

end Loop

theorem Sched.proof_mem_inv (𝒮 : M.Sched) {w w' : W} {O : Set (Res 𝔸 (S.Ret 𝒮.ch.kind × W))}
    {B : Finset 𝔸} {b : S.Ret 𝒮.ch.kind} (hstep : M.step 𝒮.ch w = some O)
    (hmem : Res.mk B (b, w') ∈ O) (hsub : B ⊆ supp (b, w')) :
    B = ∅ ∧ w' = w ∧ (b = 𝒮.l ∨ b = 𝒮.r) := by
  rw [𝒮.step_eq] at hstep
  obtain rfl := Option.some.inj hstep
  rcases hmem with h | h
  · obtain ⟨e, rfl⟩ := res_eq_empty h hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, Or.inl rfl⟩
  · obtain ⟨e, rfl⟩ := res_eq_empty h hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, Or.inr rfl⟩

theorem StepN.proof_change {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {κ : S.R a → Tree S.R X}
    {κ' : S.R a → Tree S.R Z} {w w' : W} {B N : Finset 𝔸} {c' : Tree S.R X}
    (h : M.StepN (Tree.node a κ) w B N c' w') (hav : Avoids B (Tree.node a κ')) :
    ∃ b, c' = κ b ∧ M.StepN (Tree.node a κ') w B N (κ' b) w' := by
  obtain ⟨a', κ₀, O, b, e, hstep, hmem, hsub, -, hdis, rfl, rfl⟩ := h
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨b, rfl, a, κ', O, b, rfl, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩

section Side

variable {I : Set W} {V : Type u} [Nominal 𝔸 V] {f : X → Y → V}
  {k : Tree S.R X → Tree S.R Y → Tree S.R V} {Q₁ : Finset 𝔸 → Set (X × W)}
  {Q₂ : Finset 𝔸 → Set (Y × W)} {QV : Finset 𝔸 → Set (V × W)}
  {R : Finset 𝔸 → Tree S.R V → W → Prop}

theorem proof_safeF_side_node (hQ₂ : Monotone Q₂)
    (hk : ∀ D t u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D t h₁ Q₁ → M.Safe I D u h₂ Q₂ →
      R D (k t u) kk)
    {D : Finset 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X} {c₂ : Tree S.R Y} {h₁ h₂ kk : W}
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k (Tree.node a κ) c₂))
    (s₁ : M.Safe I D (Tree.node a κ) h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ kk) :
    M.SafeF I QV R D (Tree.side f k (Tree.node a κ) c₂) kk := by
  have hup : ∀ {w : W} {N : Finset 𝔸}, D ⊆ D ∪ supp w ∪ N := fun {w N} =>
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨hsup, fun z e => ?_, fun s hs g w hsI hjs hg => ?_⟩
  · rw [Tree.side_node] at e
    exact (Tree.ret_ne_node z _ _ e.symm).elim
  · obtain ⟨hs₁, g₁, hj₁, hg₁, hw₁⟩ := proof_join_part hj hjs hg
    obtain ⟨hnf, hst⟩ := s₁.proof_unfold.2.2 s hs₁ g₁ w hsI hj₁ hw₁
    refine ⟨fun a' κ' e => ?_, fun B N c' w' hs₀ hB => ?_⟩
    · rw [Tree.side_node] at e
      obtain rfl := Tree.node_act_inj e
      exact hnf a κ rfl
    · rw [Tree.side_node] at hs₀
      obtain ⟨b, rfl, hs₀'⟩ := StepN.proof_change hs₀ ⟨D, s₁.proof_supports, hB⟩
      obtain ⟨h₁', s', hs₁', hI', hj₁', hw₁', hr⟩ := hst B N _ w' hs₀' hB
      obtain ⟨kk', ks', hkk', hks', hgw'⟩ := proof_join_unpart hj₁' hg₁ hw₁'
      exact ⟨kk', s', ks', hI', hks', hgw', hk _ (κ b) c₂ h₁' h₂ kk' hkk' hr (s₂.proof_mono hQ₂ hup)⟩

theorem proof_safeF_side_ret (hQ₁ : Monotone Q₁) {x : X}
    (hself : ∀ D u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D u h₂ Q₂ → R D (Tree.side f k (Tree.ret x) u) kk)
    (hQ : ∀ D y h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D (Tree.ret y) h₂ Q₂ → (f x y, kk) ∈ QV D)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {h₁ h₂ kk : W}
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k (Tree.ret x) c₂))
    (s₁ : M.Safe I D (Tree.ret x) h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ kk) :
    M.SafeF I QV R D (Tree.side f k (Tree.ret x) c₂) kk := by
  have hup : ∀ {w : W} {N : Finset 𝔸}, D ⊆ D ∪ supp w ∪ N := fun {w N} =>
    Finset.subset_union_left.trans Finset.subset_union_left
  rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.side_ret, Tree.bot_bind]
    exact proof_safeF_bot _ _ _ _ _
  · have hm := hQ D y h₁ h₂ kk hj s₁ s₂
    rw [Tree.side_ret, Tree.ret_bind] at hsup ⊢
    exact proof_safeF_ret hsup hm
  · have e0 : Tree.side f k (Tree.ret x) (Tree.node a κ) =
        Tree.node a fun r => Tree.side f k (Tree.ret x) (κ r) := by
      rw [Tree.side_ret, Tree.bind_node]
      congr 1
      funext r
      rw [Tree.side_ret]
    refine ⟨hsup, fun z e => ?_, fun s hs g w hsI hjs hg => ?_⟩
    · rw [e0] at e
      exact (Tree.ret_ne_node z _ _ e.symm).elim
    · obtain ⟨hs₂, g₂, hj₂, hg₂, hw₂⟩ := proof_join_part (join_comm hj) hjs hg
      obtain ⟨hnf, hst⟩ := s₂.proof_unfold.2.2 s hs₂ g₂ w hsI hj₂ hw₂
      refine ⟨fun a' κ' e => ?_, fun B N c' w' hs₁ hB => ?_⟩
      · rw [e0] at e
        obtain rfl := Tree.node_act_inj e
        exact hnf a κ rfl
      · rw [e0] at hs₁
        obtain ⟨b, rfl, hs₁'⟩ := StepN.proof_change hs₁ ⟨D, s₂.proof_supports, hB⟩
        obtain ⟨h₂', s', hs₂', hI', hj₂', hw₂', hr⟩ := hst B N _ w' hs₁' hB
        obtain ⟨kk', ks', hkk', hks', hgw'⟩ := proof_join_unpart hj₂' hg₂ hw₂'
        exact ⟨kk', s', ks', hI', hks', hgw',
          hself _ (κ b) h₁ h₂' kk' (join_comm hkk') (s₁.proof_mono hQ₁ hup) hr⟩

theorem proof_safeF_side (hQ₁ : Monotone Q₁) (hQ₂ : Monotone Q₂)
    (hk : ∀ D t u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D t h₁ Q₁ → M.Safe I D u h₂ Q₂ →
      R D (k t u) kk)
    (hself : ∀ D x u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D u h₂ Q₂ → R D (Tree.side f k (Tree.ret x) u) kk)
    (hQ : ∀ D x y h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D (Tree.ret y) h₂ Q₂ → (f x y, kk) ∈ QV D)
    {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {h₁ h₂ kk : W}
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k c₁ c₂))
    (s₁ : M.Safe I D c₁ h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ kk) :
    M.SafeF I QV R D (Tree.side f k c₁ c₂) kk := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.side_bot]
    exact proof_safeF_bot _ _ _ _ _
  · exact proof_safeF_side_ret hQ₁ (fun D => hself D x) (fun D => hQ D x) hsup s₁ s₂ hj
  · exact proof_safeF_side_node hQ₂ hk hsup s₁ s₂ hj

end Side

theorem Safe.proof_inter (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {h₁ h₂ k : W} {Q₁ : Finset 𝔸 → Set (X × W)}
    {Q₂ : Finset 𝔸 → Set (Y × W)} (hQ₁ : Monotone Q₁) (hQ₂ : Monotone Q₂)
    (s₁ : M.Safe I D c₁ h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ k) :
    M.Safe I D (𝒮.inter c₁ c₂) k (fun D => parPost 𝔸 (Q₁ D) (Q₂ D)) := by
  classical
  let R : Finset 𝔸 → Tree S.R (X × Y) → W → Prop := fun D t k =>
    ∃ (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (h₁ h₂ : W), Join h₁ h₂ k ∧ M.Safe I D c₁ h₁ Q₁ ∧
      M.Safe I D c₂ h₂ Q₂ ∧ (t = 𝒮.inter c₁ c₂ ∨ t = 𝒮.interL c₁ c₂ ∨ t = 𝒮.interR c₁ c₂)
  refine ⟨R, ⟨c₁, c₂, h₁, h₂, hj, s₁, s₂, Or.inl rfl⟩, ?_⟩
  rintro D t k ⟨c₁, c₂, h₁, h₂, hj, s₁, s₂, ht⟩
  rcases 𝒮.form_norm ht with ⟨rfl, hn₁, hn₂⟩ | rfl | rfl
  · have hsup : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂) := fun π hπ => by
      rw [𝒮.smul_inter, s₁.proof_supports π hπ, s₂.proof_supports π hπ]
    refine ⟨hsup, fun z e => ?_, fun s hs g w hsI hjs hg =>
      ⟨fun a κ e => ?_, fun B N c' w' hst hB => ?_⟩⟩
    · rw [𝒮.inter_eq hn₁ hn₂] at e
      exact (Tree.ret_ne_node z _ _ e.symm).elim
    · rw [𝒮.inter_eq hn₁ hn₂] at e
      obtain rfl := Tree.node_act_inj e
      rw [𝒮.step_eq]
      exact Option.some_ne_none _
    · obtain ⟨a, κ, O, b, e, hstep, hmem, hsub, -, -, rfl, rfl⟩ := hst
      rw [𝒮.inter_eq hn₁ hn₂] at e
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      obtain ⟨-, rfl, hb⟩ := 𝒮.proof_mem_inv hstep hmem hsub
      have hup : D ⊆ D ∪ supp w' ∪ supp (b, w') :=
        Finset.subset_union_left.trans Finset.subset_union_left
      refine ⟨k, s, hs, hsI, hjs, hg, c₁, c₂, h₁, h₂, hj, s₁.proof_mono hQ₁ hup, s₂.proof_mono hQ₂ hup, ?_⟩
      rcases hb with rfl | rfl
      · exact Or.inr (Or.inl (ite_eq_left rfl))
      · exact Or.inr (Or.inr (ite_eq_right fun e => 𝒮.ne e.symm))
  · have hsup : Supports (↑D : Set 𝔸) (𝒮.interL c₁ c₂) := fun π hπ => by
      rw [𝒮.smul_interL, s₁.proof_supports π hπ, s₂.proof_supports π hπ]
    exact proof_safeF_side (R := R) (QV := fun D => parPost 𝔸 (Q₁ D) (Q₂ D)) hQ₁ hQ₂
      (fun D t u h₁ h₂ kk hj st su => ⟨t, u, h₁, h₂, hj, st, su, Or.inl rfl⟩)
      (fun D x u h₁ h₂ kk hj st su => ⟨Tree.ret x, u, h₁, h₂, hj, st, su, Or.inr (Or.inl rfl)⟩)
      (fun D x y h₁ h₂ kk hj m₁ m₂ => ⟨h₁, h₂, hj, m₁.proof_ret_mem, m₂.proof_ret_mem⟩) hsup s₁ s₂ hj
  · have hsup : Supports (↑D : Set 𝔸) (𝒮.interR c₁ c₂) := fun π hπ => by
      rw [𝒮.smul_interR, s₁.proof_supports π hπ, s₂.proof_supports π hπ]
    exact proof_safeF_side (R := R) (QV := fun D => parPost 𝔸 (Q₁ D) (Q₂ D)) hQ₂ hQ₁
      (fun D u t h₂ h₁ kk hj su st => ⟨t, u, h₁, h₂, join_comm hj, st, su, Or.inl rfl⟩)
      (fun D y t h₂ h₁ kk hj su st =>
        ⟨t, Tree.ret y, h₁, h₂, join_comm hj, st, su, Or.inr (Or.inr rfl)⟩)
      (fun D y x h₂ h₁ kk hj m₂ m₁ => ⟨h₁, h₂, join_comm hj, m₁.proof_ret_mem, m₂.proof_ret_mem⟩)
      hsup s₂ s₁ (join_comm hj)

theorem Sched.proof_inter_triple (𝒮 : M.Sched) (hE : M.Equivariant)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (hT₁ : M.Triple c₁ P₁ Q₁)
    (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁)
    (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hJ₁ : ∀ h ∈ P₁, J c₁ h) (hL₂ : ∀ h ∈ P₂, L c₂ h) :
    M.Triple (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) := by
  have hQ : Supports (↑(sQ₁ ∪ sQ₂) : Set 𝔸) (parPost 𝔸 Q₁ Q₂) := by
    rw [Finset.coe_union]
    exact supports_parPost hQ₁ hQ₂
  refine Safe.proof_triple₀ hE hQ fun h ⟨h₁, h₂, hh₁, hh₂, hj⟩ => ⟨s₁ ∪ s₂ ∪ (sQ₁ ∪ sQ₂), ?_⟩
  refine Safe.proof_inter 𝒮 monotone_const monotone_const
    (hT₁.proof_safe_of_persInv hJ hQ₁ (proof_supports_mono ?_ hs₁) ?_ hh₁ (hJ₁ _ hh₁))
    (hT₂.proof_safe_of_persInv hL hQ₂ (proof_supports_mono ?_ hs₂) ?_ hh₂ (hL₂ _ hh₂)) hj
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_right

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Sched.proof_inter_triple_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (GAct El M₀) c₁) (hA₂ : Acts (GAct El M₀) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).Triple (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  𝒮.proof_inter_triple (withGhost_equivariant hE₀)
    (withGhost_persInv hW1) (withGhost_persInv hW1) hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂
    (fun h hh => ⟨hA₁, (hT₁ h hh _ _ (join_emp h)).1⟩)
    (fun h hh => ⟨hA₂, (hT₂ h hh _ _ (join_emp h)).1⟩)

end Ghost

end Machine

end SSA
