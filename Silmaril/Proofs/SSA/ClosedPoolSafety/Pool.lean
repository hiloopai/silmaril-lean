module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms
public import Silmaril.SSA.Krishnaswami.Par.Only.Thms
import Silmaril.Proofs.SSA.ClosedPoolSafety.Segments.Laws

/-!
# From nonblocking segments to every reachable pool

The erasure argument adapts Neel Krishnaswami's `SafeD.safeT`.
We retain the annotated witness through K5's generic stages, including
the children of a fork. Intermediate pools can be renamed to avoid
private names that collide with the proof's knowledge.
-/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- For the original effect only faults are forbidden. For the strengthened
effect the test also detects an empty outcome set in any compatible frame. -/
private abbrev avoid (M : Machine 𝔸 S W) (bad : S.Act → W → Prop) : M.SegPred :=
  fun _ _ _ c h => ¬ M.Halts bad c h

variable {bad : S.Act → W → Prop}

section Annotated

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

private theorem threadNode {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem (avoid M bad) (thrGen .nb) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    thrGen .nb (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p ∧
    M.SafeDF sem (M.PiSafe sem (avoid M bad) (thrGen .nb)) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p := by
  have hh := hn.unfold.node
  rw [Tree.cut_thr] at hh
  have ht := hh _ _ _ (SegEnd.ret _ _ _)
  rw [Tree.fs_val hn.supports] at ht
  exact ⟨ht.1 _ _ rfl, ht.2⟩

private theorem baseNode (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hf : ∀ a h, M.step a h = none → bad a h)
    {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem (avoid M bad) (thrGen .nb) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ) p)
    {g w : W} (hj : Join p.1 g w) :
    M.step ⟨k, v⟩ w ≠ none ∧ ¬ bad ⟨k, v⟩ p.1 ∧
    ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
      ∃ h', Join h' g w' ∧ M.PiSafe sem (avoid M bad) (thrGen .nb) Q Sp
        (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) := by
  have hs := hn.unfold.seg
  rw [Tree.cut_node] at hs
  have ok : ¬ bad ⟨k, v⟩ p.1 := fun h => hs ⟨_, _, _, _, .refl _ _, rfl, h⟩
  refine ⟨(hP _).safe (fun e => ok (hf _ _ e)) hj, ok, ?_⟩
  intro B b w' ha hd
  have hcut := Tree.supports_cut hn.supports
  rw [Tree.cut_node] at hcut
  have hstep : M.Step (Tree.node (⟨k, v⟩ : S.Act) fun b => Tree.cut (κ b)) w B
      (Tree.cut (κ b)) w' := by
    obtain ⟨O, hO, hm, hb, hw⟩ := ha
    exact ⟨_, _, O, b, rfl, hO, hm, hb, ⟨D, hcut, hd⟩, hw, rfl⟩
  obtain ⟨h', hj', hs'⟩ := avoid_step hW hP (bad := bad) (by
    rintro ⟨_, _, _, _, hr, he, e⟩
    exact hs ⟨_, _, _, _, hr, he, hf _ _ e⟩) hs hj hstep
  have hb : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) b := by
    refine supports_mono ?_ (supp_supports b)
    rw [supp_prod]
    exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
  refine ⟨h', hj', PiSafe.fold ⟨Tree.supports_sub_of_supports hn.supports
    (Finset.subset_union_left.trans Finset.subset_union_left) hb, hs', ?_, ?_⟩⟩
  · intro D' x h'' hx
    apply hn.unfold.exit D' x h''
    rw [Tree.cut_node]
    exact .step hj ha hd hj' hx
  · intro D' t h'' hx
    apply hn.unfold.node D' t h''
    rw [Tree.cut_node]
    exact .step hj ha hd hj' hx

end Annotated

/-- A thread may use fewer names than the current pool. The posts can be weakened
at any larger knowledge set. There is no decreasing rank in partial mode. -/
private def stage (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (bad : S.Act → W → Prop) :
    Unit → SafeRel 𝔸 S W Fml X := fun _ Q' Sp' D' c' p _ _ =>
  ∃ Q Sp D c, D ⊆ D' ∧ c' = Tree.forget c ∧
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' O D₂) ∧
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' O D₂) ∧
    M.PiSafe sem (avoid M bad) (thrGen .nb) Q Sp D c p

private theorem stages (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hf : ∀ a h, M.step a h = none → bad a h) (lvl : Fml → ℕ) :
    M.Stages False sem lvl (stage (X := X) M sem bad) (fun _ _ => True) where
  mono := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨Q, Sp, D, c, hD, hrest⟩ hd
    exact ⟨Q, Sp, D, c, hD.trans hd, hrest⟩
  unfold := by
    rintro _ Q' Sp' D' _ p m O ⟨Q, Sp, D, c, hD, rfl, hQ, hSp, hn⟩
    refine ⟨(), trivial, ?_⟩
    exact
      { sup := supports_mono hD (Tree.forget_supports hn.supports)
        bot := fun _ => id
        ret := fun x e => by
          have hx := hn.unfold.exit
          rw [Tree.forget_eq_ret e, Tree.cut_ret] at hx
          exact hQ O _ _ hD (hx _ _ _ (SegEnd.ret _ _ _))
        stop := fun κ' e => by
          obtain ⟨v, κ, rfl, _, _⟩ := Tree.forget_eq_node e
          exact hSp O _ _ hD ((threadNode hn).2.stop κ rfl)
        base := fun k v κ' e g w hj => by
          obtain ⟨v₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨hnf, _, hst⟩ := baseNode hW hP hf hn hj
          refine ⟨hnf, False.elim, fun B b w' hs hd => ?_⟩
          obtain ⟨h', hj', hr⟩ := hst B b w' hs (hd.mono_right hD)
          exact ⟨h', hj', Q, Sp, _, κ b, Finset.union_subset_union_left
            (Finset.union_subset_union_left hD), rfl, hQ, hSp, hr⟩
        fork := fun κ' e => by
          obtain ⟨⟨P, Qf⟩, κ, rfl, _, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨_, pc, pp, _, hj, h⟩ := (threadNode hn).2.fork P Qf κ rfl
          have hs : Supports (↑D : Set 𝔸) Qf := fun π hπ =>
            congrArg Prod.snd (supports_arg (Tree.supports_node_act hn.supports) π hπ)
          refine ⟨Qf, pc, pp, (supp_subset hs).trans hD, hj, False.elim, fun a ha => ?_⟩
          obtain ⟨hc, hp⟩ := h a (fun h' => ha (hD h'))
          have hd := Finset.insert_subset_insert a hD
          exact ⟨⟨_, _, _, _, hd, rfl, fun _ _ _ _ => Set.Subset.rfl,
            fun _ _ _ _ _ hq => ⟨hq, False.elim⟩, hc⟩,
            fun pp' hpp => ⟨Q, Sp, _, _, hd, rfl, hQ, hSp, hp pp' hpp⟩⟩
        join := fun a κ' e => by
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hn).1.elim
        detach := fun a κ' e => by
          obtain ⟨a₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨Qf, p₀, hj, he, h⟩ := (threadNode hn).2.detach a₀ κ rfl
          exact ⟨Qf, p₀, hj, he, Q, Sp, _, _, hD, rfl, hQ, hSp, h⟩
        newlock := fun κ' e => by
          obtain ⟨Rf, κ, rfl, _, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨_, pR, p₀, hm, hj, h⟩ := (threadNode hn).2.newlock Rf κ rfl
          have hs : Supports (↑D : Set 𝔸) (show Fml from Rf) :=
            supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inr .newlock)
              (Tree.supports_node_act hn.supports)
          exact ⟨Rf, pR, p₀, (supp_subset hs).trans hD, hm, hj, False.elim, fun ℓ hl p' hp' =>
            ⟨Q, Sp, _, _, Finset.insert_subset_insert ℓ hD, rfl, hQ, hSp,
              h ℓ (fun h' => hl (hD h')) p' hp'⟩⟩
        acquire := fun ℓ κ' e => by
          obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
          exact (threadNode hn).1.elim
        release := fun ℓ κ' e => by
          obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := (threadNode hn).2.release ℓ₀ κ rfl
          exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', False.elim, fun p' hp' =>
            ⟨Q, Sp, _, _, hD, rfl, hQ, hSp, h p' hp'⟩⟩
        destroy := fun ℓ κ' e => by
          obtain ⟨ℓ₀, κ, rfl, rfl, rfl⟩ := Tree.forget_eq_node e
          obtain ⟨Rf, p₀, hj, h⟩ := (threadNode hn).2.destroy ℓ₀ κ rfl
          exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
            ⟨Q, Sp, _, _, Finset.union_subset_union_left hD, rfl, hQ, hSp, h pR hpR p' hp'⟩⟩ }

variable {lvl : Fml → ℕ} {𝒬 : Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {μ : Multiset Unit}
  {σ : St 𝔸 S X} {k g w : W}

private theorem enabled (hSt : M.Stages False sem lvl (stage (X := X) M sem bad) (fun _ _ => True))
    (hg : GoodPool False sem lvl (stage M sem bad) 𝒬 μ D σ k) :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hG, _⟩ := hg
  have hen : ∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i := by
    intro i t ht hn
    obtain ⟨_, _, _, _, _, rfl, _, _, hs⟩ := hG.safe i t ht
    refine ⟨_, ht, hn, ?_, ?_⟩
    · intro ℓ κ e
      obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
      exact (threadNode hs).1.elim
    · intro a κ e
      obtain ⟨_, _, rfl, _, _⟩ := Tree.forget_eq_node e
      exact (threadNode hs).1.elim
  refine ⟨hen, ?_⟩
  by_cases he : ∃ i, σ.Enabled i
  · exact .inr he
  have hall : ∀ i t, σ.tree i = some t → Ended t := by
    intro i t ht
    by_contra hn
    exact he ⟨i, hen i t ht hn⟩
  rcases hall Thr.main _ (St.tree_main σ) with ⟨x, hx⟩ | ⟨κ, hκ⟩
  · exact .inl ⟨x, St.done_iff.2 ⟨by rw [St.tree_main, hx], hall⟩⟩
  · obtain ⟨_, _, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe Thr.main _ (St.tree_main σ))
    exact (hF.stop κ hκ).elim

private theorem notStuck (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hg : GoodPool False sem lvl (stage M sem (obstruction M)) 𝒬 μ D σ k) (hj : Join k g w) :
    ¬ M.PoolStuck σ w := by
  have hf : ∀ a h, M.step a h = none → obstruction M a h := fun _ _ e => .inl e
  rintro (⟨hnd, hno⟩ | ⟨i, k₀, v, κ, ht, he⟩)
  · rcases (enabled (stages hW hP hf lvl) hg).2 with hd | ⟨j, he⟩
    · exact hnd hd
    · exact hno j he
  · obtain ⟨_, _, P, _, _, _, _, _, _, hG, _⟩ := hg
    obtain ⟨_, e, _, _, hp⟩ := hG.focus (St.mem_threads.2 ⟨_, ht⟩)
    obtain ⟨_, _, hj'⟩ := join_assoc (show Join (P i).1 e.1 k from hp.1) hj
    obtain ⟨_, _, _, _, _, hc, _, _, hn⟩ := hG.safe i _ ht
    obtain ⟨_, _, rfl, rfl, _⟩ := Tree.forget_eq_node hc.symm
    exact (baseNode hW hP hf hn hj').2.1 (.inr ⟨_, _, hj', he⟩)

/-- Track the good state up to renaming. A raw pool step need not avoid
names present only in the proof, so merely inverting the step is insufficient. -/
private theorem reachesGood (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hSt : M.Stages False sem lvl (stage (X := X) M sem bad) (fun _ _ => True))
    {σ' : St 𝔸 S X} {w' : W} (hr : M.PoolReaches σ w σ' w')
    (π : FinPerm 𝔸) (hG : GoodPool False sem lvl (stage M sem bad) 𝒬 μ D (π • σ) k)
    (hj : Join k g (π • w)) :
    ∃ ρ : FinPerm 𝔸, ∃ μ' D' k', GoodPool False sem lvl (stage M sem bad) 𝒬 μ' D' (ρ • σ') k' ∧
      Join k' g (ρ • w') := by
  induction hr generalizing π μ D k with
  | refl => exact ⟨π, μ, D, k, hG, hj⟩
  | @step σ σ₁ σ' w w₁ w' B hs _ ih =>
    have he := withSched_equivariant hE
    have hx := hs.exits_body.smul he π
    rw [smul_body] at hx
    obtain ⟨_, y, v, hav, heq⟩ := hx.avoiding he D
    obtain ⟨ρ, eh, _⟩ := Res.mk_eq_mk.1 heq
    have ey : Sum.inr (ρ • π • σ₁) = y := congrArg Prod.fst eh
    have ev : ρ • π • w₁ = v := congrArg Prod.snd eh
    rw [← ey, ← ev, ← mul_smul, ← mul_smul] at hav
    have hb := hG.body_safe hSt hW
    have hb' := hb.conseq (Q' := fun _ => {z | ∃ d,
      z ∈ turnPost False sem lvl (stage M sem bad) (fun _ _ => True) 𝒬 μ d}) fun d _ h => ⟨d, h⟩
    obtain ⟨k', _, _, rfl, h1, h2, _, hpost⟩ := Safe.exitsAv hav hb' rfl (join_emp k) hj
    obtain rfl := join_func (join_emp k') h1
    obtain ⟨_, _, hg⟩ := hpost
    exact ih (ρ * π) hg h2

private theorem init [Nonempty Fml] (hSt : M.Stages False sem lvl (stage (X := X) M sem bad)
    (fun _ _ => True)) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem (avoid M bad) (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp))
    (hk : supp k ⊆ D) :
    ∃ μ, GoodPool False sem lvl (stage M sem bad) 𝒬 μ D (St.init (Tree.forget c)) k := by
  have hs : stage M sem bad () (retPost False 𝒬) (fun _ _ => ∅) D (Tree.forget c) (k, emp) ⊤ ∅ :=
    ⟨_, _, D, c, subset_rfl, rfl, fun _ _ _ _ _ hy => ⟨hy, False.elim⟩,
      fun _ _ _ _ => Set.Subset.rfl, hn⟩
  exact goodPool_init hSt hs hk

theorem pool_nonblocking [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem (mustNb M) (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp))
    (hk : supp k ⊆ D) (hj : Join k g w) :
    ¬ M.PoolFaults (St.init (Tree.forget c)) w ∧ ¬ M.PoolDeadlocks (St.init (Tree.forget c)) w := by
  have hSt := stages (sem := sem) (X := X) hW hP
    (bad := obstruction M) (fun _ _ e => .inl e) (fun _ => 0)
  obtain ⟨μ, hG⟩ := init hSt hn hk
  have he := withSched_equivariant hE
  constructor
  · intro hf
    exact (hG.run_safe hSt hW).not_faults he rfl (join_emp k) hj (faults_of_poolFaults hE hf)
  · rintro ⟨σ', w', hr, hbad⟩
    obtain ⟨π, _, _, _, hG', hj'⟩ := reachesGood hE hW hSt hr 1
      (by rwa [one_smul]) (by rwa [one_smul])
    have hb := (body_blocked_iff.2 hbad).smul he π
    rw [smul_body] at hb
    exact notStuck hW hP hG' hj' (body_blocked_iff.1 hb)

/-- An extension of a machine agrees on all steps of a fault-free pool. -/
private theorem reaches_of_sub {N : Machine 𝔸 S W} (hs : M.Sub N)
    {σ' : St 𝔸 S X} {w' : W} (hr : N.PoolReaches σ w σ' w') (hf : ¬ M.PoolFaults σ w) :
    M.PoolReaches σ w σ' w' := by
  induction hr with
  | refl => exact .refl _ _
  | @step σ τ _ w v _ B ht _ ih =>
    have hu : M.PoolStep σ w B τ v := by
      cases ht with
      | base h ha hd =>
        obtain ⟨O, he, ho, hsub, hw⟩ := ha
        refine .base h ⟨O, ?_, ho, hsub, hw⟩ hd
        exact (hs.step_eq (fun e => hf ⟨_, _, .refl _ _, .base h e⟩)).trans he
      | fork h ha hw => exact .fork h ha hw
      | join h ha => exact .join h ha
      | detach h ha => exact .detach h ha
      | newlock h ha hw => exact .newlock h ha hw
      | acquire h ha => exact .acquire h ha
      | release h ha => exact .release h ha
      | destroy h ha => exact .destroy h ha
    refine .step hu (ih ?_)
    rintro ⟨_, _, h', e⟩
    exact hf ⟨_, _, .step hu h', e⟩

/-- Any lawful segment predicate suffices to exclude scheduler waits when the
thread generators have `nb`. This also covers runs in a larger machine. -/
theorem pool_enabled [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {N : Machine 𝔸 S W} (hs : M.Sub N)
    {Ψ : M.SegPred} (hl : M.SegLaws Ψ) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem Ψ (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp))
    (hk : supp k ⊆ D) (hj : Join k g w) {w' : W}
    (hr : N.PoolReaches (St.init (Tree.forget c)) w σ w') :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) := by
  let bad := fun a h => M.step a h = none
  have hv : M.PiSafe sem (avoid M bad) (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp) := by
    refine ⟨M.PiSafe sem Ψ (thrGen .nb), hn, ?_⟩
    intro Q Sp D c p ht
    have h := ht.unfold
    exact ⟨h.sup, hl.safe h.seg, h.exit, h.node⟩
  have hSt := stages (sem := sem) (X := X) hW hP (bad := bad) (fun _ _ => id) (fun _ => 0)
  obtain ⟨μ, hg⟩ := init hSt hv hk
  have hf := (hg.run_safe hSt hW).not_faults (withSched_equivariant hE) rfl (join_emp k) hj
  have hr' := reaches_of_sub hs hr (mt (faults_of_poolFaults hE) hf)
  obtain ⟨π, _, _, _, ht, _⟩ := reachesGood hE hW hSt hr' 1
    (by rwa [one_smul]) (by rwa [one_smul])
  obtain ⟨hall, hnext⟩ := enabled hSt ht
  constructor
  · intro i t he he'
    apply (St.enabled_smul (π := π)).1
    exact hall (π • i) (π • t) (by rw [St.smul_tree, he]; rfl) (mt ended_smul.1 he')
  · rcases hnext with ⟨x, hx⟩ | ⟨i, hi⟩
    · exact .inl ⟨π⁻¹ • x, (St.done_smul (π := π)).1 (by rwa [smul_inv_smul])⟩
    · exact .inr ⟨π⁻¹ • i, (St.enabled_smul (π := π)).1 (by rwa [smul_inv_smul])⟩

end SSA.ClosedPoolSafety.Proofs
