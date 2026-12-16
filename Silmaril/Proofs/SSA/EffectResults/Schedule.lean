module

public import Silmaril.SSA.EffectResults.Defs
import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms

/-!
# Constructing a schedule for Neel Krishnaswami's existential nonblocking predicate

One thread at a time runs its ordinary segment. Steps inside it need only
retain a possible completion in the current frame. The other threads keep
the full predicate for every frame. The erasure and resource bookkeeping
adapt Krishnaswami's `SafeD.safeT`, `GoodAt.step_base` and Silmaril's
`ClosedPoolSafety` proof of K5.
-/

public section

universe u

namespace SSA.EffectResults.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}

noncomputable section

private abbrev May (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) :=
  M.Diverges c w ∨ ∃ o, M.ExitsTo c w o

/-- A segment in progress retains the original effect obligations at every end. -/
private abbrev Segment (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    SafeRelD 𝔸 S W Fml X :=
  M.PiSafeF sem (fun _ _ _ c h => ¬ M.Faults c h) (thrGen .nb) (M.PiSafe sem M.psiNb (thrGen .nb))

section Annotated

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

private theorem threadNode {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hn : Segment M sem Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    thrGen .nb (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p ∧
    M.SafeDF sem (M.PiSafe sem M.psiNb (thrGen .nb)) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p := by
  have hh := hn.node
  rw [Tree.cut_thr] at hh
  have ht := hh _ _ _ (SegEnd.ret _ _ _)
  rw [Tree.fs_val hn.sup] at ht
  exact ⟨ht.1 _ _ rfl, ht.2⟩

private theorem baseNode (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}
    (hn : Segment M sem Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ) p)
    {g w : W} (hj : Join p.1 g w) :
    M.step ⟨k, v⟩ w ≠ none ∧
    ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
      ∃ h', Join h' g w' ∧ Segment M sem Q Sp
        (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) := by
  have hs := hn.seg
  rw [Tree.cut_node] at hs
  have ok : M.step ⟨k, v⟩ p.1 ≠ none := fun h => hs ⟨_, _, _, _, .refl _ _, rfl, h⟩
  refine ⟨(hP _).safe ok hj, ?_⟩
  intro B b w' ha hd
  have hcut := Tree.supports_cut hn.sup
  rw [Tree.cut_node] at hcut
  have hstep : M.Step (Tree.node (⟨k, v⟩ : S.Act) fun b => Tree.cut (κ b)) w B
      (Tree.cut (κ b)) w' := by
    obtain ⟨O, hO, hm, hb, hw⟩ := ha
    exact ⟨_, _, O, b, rfl, hO, hm, hb, ⟨D, hcut, hd⟩, hw, rfl⟩
  have hp := persInv_acts (X := Tree.End 𝔸 Fml S X) hW
    (𝒜 := fun _ : S.Act => True) fun a _ => hP a
  obtain ⟨h', hj', _, hs'⟩ := hp.frame ⟨acts_true _, hs⟩ hj hstep
  have hb : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) b := by
    refine supports_mono ?_ (supp_supports b)
    rw [supp_prod]
    exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
  refine ⟨h', hj', ⟨Tree.supports_sub_of_supports hn.sup
    (Finset.subset_union_left.trans Finset.subset_union_left) hb, hs', ?_, ?_⟩⟩
  · intro D' x h'' hx
    apply hn.exit D' x h''
    rw [Tree.cut_node]
    exact .step hj ha hd hj' hx
  · intro D' t h'' hx
    apply hn.node D' t h''
    rw [Tree.cut_node]
    exact .step hj ha hd hj' hx

/-- Unrestricted runs track only safety. The chosen run has all threads ready
except possibly one active thread with a possible completion at the current world. -/
private inductive Phase (W : Type u)
  | any
  | ready
  | active (w : W)

private def track (M : Machine 𝔸 S W) (z : Phase W) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W) : Prop :=
  match z with
  | .any => True
  | .ready => M.psiNb _ D (Tree.cut c) h
  | .active w => May M (Tree.cut c) w

/-- In a structural turn all ordinary actions are disabled. This auxiliary
machine is used only to transport the registry through a thread operation. -/
private def turns (M : Machine 𝔸 S W) (b : Bool) : Machine 𝔸 S W :=
  if b then ⟨fun _ _ => some ∅⟩ else M

private def phase (b : Bool) (z : Phase W) : Phase W := if b then .ready else z

private theorem fresh (b : Bool) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem M.psiNb (thrGen .nb) Q Sp D c p) :
    Segment M sem Q Sp D c p ∧ track M (phase b .any) D c p.1 := by
  have u := hn.unfold
  refine ⟨⟨u.sup, psiNb_safe u.seg, u.exit, u.node⟩, ?_⟩
  cases b
  · trivial
  · exact u.seg

end Annotated

private def stage (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (b : Bool) :
    Phase W → SafeRel 𝔸 S W Fml X := fun z Q' Sp' D' c' p _ _ =>
  ∃ Q Sp D c, D ⊆ D' ∧ c' = Tree.forget c ∧
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' O D₂) ∧
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' O D₂) ∧
    Segment M sem Q Sp D c p ∧ track M (phase b z) D c p.1

private theorem stages (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) (b : Bool) :
    (turns M b).Stages False sem (fun _ => 0) (stage (X := X) M sem b) (fun _ _ => True) where
  mono := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨Q, Sp, D, c, hD, hrest⟩ hd
    exact ⟨Q, Sp, D, c, hD.trans hd, hrest⟩
  unfold := by
    rintro _ Q' Sp' D' _ p m O ⟨Q, Sp, D, c, hD, rfl, hQ, hSp, hn, _⟩
    refine ⟨.any, trivial, ?_⟩
    exact
      { sup := supports_mono hD (Tree.forget_supports hn.sup)
        bot := fun _ => id
        ret := fun x e => by
          have hx := hn.exit
          rw [Tree.forget_eq_ret e, Tree.cut_ret] at hx
          exact hQ O _ _ hD (hx _ _ _ (SegEnd.ret _ _ _))
        stop := fun κ' e => by
          obtain ⟨v, κ, rfl, _, _⟩ := Tree.forget_eq_node e
          exact hSp O _ _ hD ((threadNode hn).2.stop κ rfl)
        base := fun k v κ' e g w hj => by
          obtain ⟨v₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          cases b
          · obtain ⟨hnf, hst⟩ := baseNode hW hP hn hj
            refine ⟨hnf, False.elim, fun B x w' hs hd => ?_⟩
            obtain ⟨h', hj', hr⟩ := hst B x w' hs (hd.mono_right hD)
            exact ⟨h', hj', Q, Sp, _, κ x, Finset.union_subset_union_left
              (Finset.union_subset_union_left hD), rfl, hQ, hSp, hr, trivial⟩
          · refine ⟨Option.some_ne_none _, False.elim, fun _ _ _ hs _ => ?_⟩
            obtain ⟨_, he, hx, _⟩ := hs
            obtain rfl := Option.some.inj he
            exact hx.elim
        fork := fun κ' e => by
          obtain ⟨⟨P, Qf⟩, κ, rfl, _, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨_, pc, pp, _, hj, h⟩ := (threadNode hn).2.fork P Qf κ rfl
          have hs : Supports (↑D : Set 𝔸) Qf := fun π hπ =>
            congrArg Prod.snd (supports_arg (Tree.supports_node_act hn.sup) π hπ)
          refine ⟨Qf, pc, pp, (supp_subset hs).trans hD, hj, False.elim, fun a ha => ?_⟩
          obtain ⟨hc, hp⟩ := h a (fun h' => ha (hD h'))
          have hd := Finset.insert_subset_insert a hD
          exact ⟨⟨_, _, _, _, hd, rfl, fun _ _ _ _ => Set.Subset.rfl,
            fun _ _ _ _ _ hq => ⟨hq, False.elim⟩, fresh b hc⟩,
            fun pp' hpp => ⟨Q, Sp, _, _, hd, rfl, hQ, hSp, fresh b (hp pp' hpp)⟩⟩
        join := fun a κ' e => by
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hn).1.elim
        detach := fun a κ' e => by
          obtain ⟨a₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨Qf, p₀, hj, he, h⟩ := (threadNode hn).2.detach a₀ κ rfl
          exact ⟨Qf, p₀, hj, he, Q, Sp, _, _, hD, rfl, hQ, hSp, fresh b h⟩
        newlock := fun κ' e => by
          obtain ⟨Rf, κ, rfl, _, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨_, pR, p₀, hm, hj, h⟩ := (threadNode hn).2.newlock Rf κ rfl
          have hs : Supports (↑D : Set 𝔸) (show Fml from Rf) :=
            supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inr .newlock)
              (Tree.supports_node_act hn.sup)
          exact ⟨Rf, pR, p₀, (supp_subset hs).trans hD, hm, hj, False.elim, fun ℓ hl p' hp' =>
            ⟨Q, Sp, _, _, Finset.insert_subset_insert ℓ hD, rfl, hQ, hSp,
              fresh b (h ℓ (fun h' => hl (hD h')) p' hp')⟩⟩
        acquire := fun ℓ κ' e => by
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hn).1.elim
        release := fun ℓ κ' e => by
          obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := (threadNode hn).2.release ℓ₀ κ rfl
          exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', False.elim, fun p' hp' =>
            ⟨Q, Sp, _, _, hD, rfl, hQ, hSp, fresh b (h p' hp')⟩⟩
        destroy := fun ℓ κ' e => by
          obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨Rf, p₀, hj, h⟩ := (threadNode hn).2.destroy ℓ₀ κ rfl
          exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
            ⟨Q, Sp, _, _, Finset.union_subset_union_left hD, rfl, hQ, hSp, fresh b (h pR hpR p' hp')⟩⟩ }

variable {𝒬 : Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {σ : St 𝔸 S X} {k g w : W}

private theorem chooseStep (hE : M.Equivariant) {a : S.Act} {κ : S.R a → Tree S.R X}
    (hh : May M (Tree.node a κ) w) (D : Finset 𝔸) :
    ∃ B b w', M.ActStep a w B b w' ∧ Disjoint B D ∧ May M (κ b) w' := by
  rcases hh with hd | ⟨_, _, _, _, he, _⟩
  · rcases hd.unfold with hb | ⟨_, _, _, hs, hd'⟩
    · exact (Tree.bot_ne_node _ _ hb.symm).elim
    obtain ⟨π, hs', hB⟩ := hs.rename hE D
    obtain ⟨b, ha, _, eq⟩ := step_node_iff.mp hs'
    exact ⟨_, b, _, ha, hB, .inl (eq ▸ hd'.smul hE π)⟩
  · obtain ⟨_, _, _, he', _⟩ := he.avoiding hE D
    obtain ⟨_, b, _, _, ha, _, hx, eq⟩ := exits_node_iff.mp he'.exits
    have hB := he'.disjoint
    rw [eq] at hB
    exact ⟨_, b, _, ha, hB.mono_left Finset.subset_union_left, .inr ⟨_, _, _, _, hx, rfl⟩⟩

private def Base (σ : St 𝔸 S X) (i : Thr 𝔸) : Prop :=
  ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X),
    σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ)

/-- On reaching a boundary the ordinary cut is a return or bottom,
so all compatible frames can again be admitted. -/
private theorem restart {i : Thr 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.tree i = some (Tree.forget c)) (hm : May M (Tree.cut c) w) (h : W) (D : Finset 𝔸) :
    ∃ z, track M z D c h ∧ (z = .ready ∨ z = .active w ∧ Base σ i) := by
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨a, v, κ, rfl⟩ | ⟨l, v, κ, rfl⟩
  · refine ⟨.ready, ?_, .inl rfl⟩
    unfold track
    rw [Tree.cut_bot]
    exact fun _ _ _ => ⟨M.not_faults_bot, NbAt.bot _ _⟩
  · refine ⟨.ready, ?_, .inl rfl⟩
    unfold track
    rw [Tree.cut_ret]
    exact psiNb_ret _ _ _
  · rw [Tree.forget_node (S := S) (.inl a) v κ] at ht
    exact ⟨.active w, hm, .inr ⟨rfl, a, v, _, ht⟩⟩
  · refine ⟨.ready, ?_, .inl rfl⟩
    unfold track
    rw [Tree.cut_thr]
    exact psiNb_ret _ _ _

private def Serial (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (𝒬 : Set (X × Part 𝔸 W Fml)) (σ : St 𝔸 S X) (w : W) : Prop :=
  ∃ D k g Qa Rl P Rp xT xL τ Rk Ob, Join k g w ∧
    GoodAt False sem (fun _ => 0) (stage M sem false) 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob ∧
    ((∀ j, Rk j = .ready) ∨
      ∃ i, Base σ i ∧ Rk i = .active w ∧ ∀ j, j ≠ i → Rk j = .ready)

private theorem serial_of_ready {μ : Multiset (Phase W)}
    (hg : GoodPool False sem (fun _ => 0) (stage M sem true) 𝒬 μ D σ k) (hj : Join k g w) :
    Serial M sem 𝒬 σ w := by
  obtain ⟨Qa, Rl, P, Rp, xT, xL, τ, _, Ob, hG, _⟩ := hg
  refine ⟨D, k, g, Qa, Rl, P, Rp, xT, xL, τ, fun _ => .ready, Ob, hj, ?_, .inl fun _ => rfl⟩
  exact { hG with safe := hG.safe }

private theorem ordinary (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {Qa Rl P Rp xT xL τ Rk Ob}
    (hg : GoodAt False sem (fun _ => 0) (stage M sem false) 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob)
    (hj : Join k g w) {i : Thr 𝔸} (hi : Base σ i)
    (hz : Rk i = .ready ∨ Rk i = .active w) (ho : ∀ j, j ≠ i → Rk j = .ready) :
    ∃ B σ' w', M.PoolStep σ w B σ' w' ∧ Serial M sem 𝒬 σ' w' := by
  obtain ⟨a, v, κ', ht⟩ := hi
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  obtain ⟨r, e, hr, hre, hie⟩ := hg.focus hi
  obtain ⟨g', he, hw⟩ := join_assoc hie.1 hj
  obtain ⟨Q, Sp, d, _, hd, eq, hQ, hSp, hn, hm⟩ := hg.safe i _ ht
  obtain ⟨v₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node eq.symm
  have ht' : May M (Tree.node (⟨a, v₀⟩ : S.Act) (fun b => Tree.cut (κ b))) w := by
    rw [← Tree.cut_node a v₀ κ]
    rcases hz with hz | hz <;> rw [hz] at hm
    · exact (psiNb_out hm hw).2
    · exact hm
  obtain ⟨B, b, w', ha, hB, hb⟩ := chooseStep hE ht' D
  obtain ⟨h', hj', hn'⟩ := (baseNode hW hP hn hw).2 B b w' ha (hB.mono_right hd)
  obtain ⟨k', hk', hkg⟩ := join_assoc' hj' he
  let t' := Tree.forget (κ b)
  let σ' := σ.setTree i t'
  let D' := D ∪ supp w ∪ supp (b, w')
  let d' := d ∪ supp w ∪ supp (b, w')
  let p' : Part 𝔸 W Fml := (h', (P i).2)
  have hSt := stages (X := X) (sem := sem) hW hP false
  have hD : D ⊆ D' := Finset.subset_union_left.trans Finset.subset_union_left
  have htNext : σ'.tree i = some t' := St.tree_setTree_self hi ⟨_, Tree.forget_supports hn'.sup⟩
  obtain ⟨z, hzNext, hcase⟩ := restart htNext hb h' d'
  have hs : stage M sem false z (postQ False 𝒬 i) (postS False sem Qa i) D' t' p'
      (thrLvl (fun _ => 0) Qa i) (Ob i) :=
    ⟨Q, Sp, d', κ b, Finset.union_subset_union_left (Finset.union_subset_union_left hd),
      rfl, hQ, hSp, hn', hzNext⟩
  obtain ⟨xT', hT, hwhole⟩ :=
    rebuild (p' := p') (z' := ((k', τ) : Part 𝔸 W Fml)) hi hr hre ⟨hk', hie.2⟩
  refine ⟨B, σ', w', .base ht ha (hB.mono_right (supp_subset (hg.supports hSt))), D', k', g,
    Qa, Rl, Function.update P i p', Rp, xT', xL, τ, Function.update Rk i z,
    Function.update Ob i (Ob i), hkg, ?_, ?_⟩
  · dsimp only [σ']
    exact
      { threads := by rw [St.threads_setTree]; exact hT
        locks := by rw [St.lk_setTree]; exact hg.locks
        whole := hwhole
        hdls := fun a => by rw [St.mode_setTree]; exact hg.hdls a
        cells := fun ℓ => by rw [St.lk_setTree]; exact hg.cells ℓ
        safe := hg.safe_step hSt hD hi hs
        det := fun a h => hg.det a (by rwa [St.mode_setTree] at h)
        free := fun ℓ h => hg.free ℓ (by rwa [St.lk_setTree] at h)
        held := fun ℓ h => hg.held ℓ (by rwa [St.lk_setTree] at h)
        heldInv := False.elim
        lockNoHeld := False.elim
        thrD := by rw [St.thr_dom_setTree]; exact hg.thrD.trans hD
        lkD := by rw [St.lk_setTree]; exact hg.lkD.trans hD
        kD := by
          dsimp only [D']
          rw [supp_prod, hW _ _ _ hkg]
          exact (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
        tokD := hg.tokD.trans hD }
  · have hother : ∀ j, j ≠ i → Function.update Rk i z j = .ready := by
      intro j hj
      rw [Function.update_of_ne hj, ho j hj]
    rcases hcase with hr | ⟨hr, hbase⟩
    · refine .inl fun j => ?_
      by_cases hj : j = i
      · rw [hj, Function.update_self, hr]
      · exact hother j hj
    · exact .inr ⟨i, hbase, (Function.update_self _ _ _).trans hr, hother⟩

private theorem structural_step {B : Finset 𝔸} {σ' : St 𝔸 S X} {w' : W}
    (hs : (turns M true).PoolStep σ w B σ' w') : M.PoolStep σ w B σ' w' := by
  cases hs with
  | base _ ha _ =>
    obtain ⟨_, he, hx, _⟩ := ha
    obtain rfl := Option.some.inj he
    exact hx.elim
  | fork h ha hw => exact .fork h ha hw
  | join h ha => exact .join h ha
  | detach h ha => exact .detach h ha
  | newlock h ha hw => exact .newlock h ha hw
  | acquire h ha => exact .acquire h ha
  | release h ha => exact .release h ha
  | destroy h ha => exact .destroy h ha

private theorem structural (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {μ : Multiset (Phase W)}
    (hg : GoodPool False sem (fun _ => 0) (stage M sem true) 𝒬 μ D σ k) (hj : Join k g w)
    (hb : ¬ ∃ i, Base σ i) :
    (∃ x, σ.Done x) ∨ (∃ i, σ.tree i = some ⊥) ∨
      ∃ B σ' w', M.PoolStep σ w B σ' w' ∧ Serial M sem 𝒬 σ' w' := by
  have hSt := stages (X := X) (sem := sem) hW hP true
  have he : (turns M true).Equivariant := by
    intro π a w
    simp [turns]
  have hi : (turns M true).NoInvent := by
    intro a w O h o ho
    obtain rfl := Option.some.inj h
    exact ho.elim
  have hs := hg.body_safe hSt hW
  have hnf := hs.not_faults (withSched_equivariant he) rfl (join_emp k) hj
  have hnb : ¬ (turns M true).PoolStuck σ w := by
    rintro (⟨hnd, hno⟩ | ⟨i, a, v, κ, ht, _⟩)
    · obtain ⟨_, _, _, _, _, _, _, _, _, hG, _⟩ := hg
      have hall : ∀ i t, σ.tree i = some t → Ended t := by
        intro i t ht
        by_contra hn
        obtain ⟨_, _, _, _, _, rfl, _, _, hu, _⟩ := hG.safe i t ht
        refine hno i ⟨_, ht, hn, ?_, ?_⟩
        · intro ℓ κ e
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hu).1.elim
        · intro a κ e
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hu).1.elim
      rcases hall Thr.main _ (St.tree_main σ) with ⟨x, hx⟩ | ⟨κ, hκ⟩
      · exact hnd ⟨x, St.done_iff.mpr ⟨by rw [St.tree_main, hx], hall⟩⟩
      · obtain ⟨_, _, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe Thr.main _ (St.tree_main σ))
        exact (hF.stop κ hκ).elim
    · exact hb ⟨i, a, v, κ, ht⟩
  rcases ClosedPoolSafety.progress he hi (mt body_faults_iff.mpr hnf) hnb with
    hd | hd | ⟨_, σ₁, _, hstep⟩
  · exact .inl hd
  · exact .inr (.inl hd)
  obtain ⟨B, y, w', ha, eq⟩ := hstep.exits_body.avoiding (withSched_equivariant he) D
  obtain ⟨π, eh, _⟩ := Res.mk_eq_mk.mp eq
  have ey : Sum.inr (π • σ₁) = y := congrArg Prod.fst eh
  rw [← ey] at ha
  have ht := body_exits_inr ha.exits (ha.disjoint.mono_right (supp_subset (hg.supports hSt)))
  have hs' := hs.conseq (Q' := fun _ => {z | ∃ d,
    z ∈ turnPost False sem (fun _ => 0) (stage M sem true) (fun _ _ => True) 𝒬 μ d})
    fun d _ h => ⟨d, h⟩
  obtain ⟨k', _, _, rfl, h1, h2, _, hpost⟩ := Safe.exitsAv ha hs' rfl (join_emp k) hj
  obtain rfl := join_func (join_emp k') h1
  obtain ⟨_, _, hG⟩ := hpost
  exact .inr (.inr ⟨B, _, w', structural_step ht, serial_of_ready hG h2⟩)

private theorem serial_step (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hs : Serial M sem 𝒬 σ w) :
    (∃ x, σ.Done x) ∨ (∃ i, σ.tree i = some ⊥) ∨
      ∃ B σ' w', M.PoolStep σ w B σ' w' ∧ Serial M sem 𝒬 σ' w' := by
  obtain ⟨D, k, g, Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hj, hG, hz⟩ := hs
  rcases hz with hz | ⟨i, ht, ha, ho⟩
  · by_cases hb : ∃ i, Base σ i
    · obtain ⟨i, ht⟩ := hb
      exact .inr (.inr (ordinary hE hW hP hG hj ht (.inl (hz i)) (fun j _ => hz j)))
    have hh : GoodAt False sem (fun _ => 0) (stage M sem true) 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob :=
      { hG with
        safe := fun i t ht => by
          have hh := hG.safe i t ht
          rw [hz i] at hh
          exact hh }
    exact structural hW hP ⟨Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hh, rfl⟩ hj hb
  · exact .inr (.inr (ordinary hE hW hP hG hj ht (.inr ha) ho))

/-- If no pool exit exists, the serial states with no exit form a
postfixed point of the pool-divergence operator. -/
private theorem completes (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hs : Serial M sem 𝒬 σ w) :
    M.PoolDiverges σ w ∨ ∃ B x w', M.PoolExits σ w B x w' := by
  by_cases hx : ∃ B x w', M.PoolExits σ w B x w'
  · exact .inr hx
  left
  refine ⟨fun σ w => Serial M sem 𝒬 σ w ∧ ¬ ∃ B x w', M.PoolExits σ w B x w',
    ⟨hs, hx⟩, ?_⟩
  rintro _ _ ⟨hh, hn⟩
  rcases serial_step hE hW hP hh with ⟨x, hd⟩ | hb | ⟨B, σ', w', hu, hv⟩
  · exact (hn ⟨_, x, _, .done hd⟩).elim
  · exact .inl hb
  · refine .inr ⟨B, σ', w', hu, hv, ?_⟩
    rintro ⟨_, _, _, he⟩
    exact hn ⟨_, _, _, .step hu he⟩

theorem pool_nb [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem M.psiNb (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp))
    (hk : supp k ⊆ D) (hj : Join k g w) :
    ¬ M.PoolFaults (St.init (Tree.forget c)) w ∧
      (M.PoolDiverges (St.init (Tree.forget c)) w ∨ ∃ B x w', M.PoolExits (St.init (Tree.forget c)) w B x w') := by
  have init : ∀ b, ∃ μ, GoodPool False sem (fun _ => 0) (stage M sem b) 𝒬 μ D (St.init (Tree.forget c)) k := by
    intro b
    have hs : stage M sem b .any (retPost False 𝒬) (fun _ _ => ∅) D (Tree.forget c) (k, emp) ⊤ ∅ :=
      ⟨_, _, D, c, subset_rfl, rfl, fun _ _ _ _ _ hy => ⟨hy, False.elim⟩,
        fun _ _ _ _ => Set.Subset.rfl, fresh b hn⟩
    exact goodPool_init (stages hW hP b) hs hk
  obtain ⟨_, hG⟩ := init false
  obtain ⟨_, hR⟩ := init true
  refine ⟨fun hf => ?_, completes hE hW hP (serial_of_ready hR hj)⟩
  exact (hG.run_safe (stages hW hP false) hW).not_faults (withSched_equivariant hE)
    rfl (join_emp k) hj (faults_of_poolFaults hE hf)

end
end SSA.EffectResults.Proofs
