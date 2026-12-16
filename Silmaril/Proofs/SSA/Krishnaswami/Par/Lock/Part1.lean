module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Lock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section BigStar

variable {W : Type*} [SepAlg W] {ι : Type*} [DecidableEq ι]

theorem BigStar.proof_erase {R : ι → Set W} {F : Finset ι} {ρ : W} (h : BigStar R F ρ) {i : ι}
    (hi : i ∈ F) : ∃ r ρ', r ∈ R i ∧ BigStar R (F.erase i) ρ' ∧ Join r ρ' ρ := by
  induction h with
  | nil => exact (Finset.notMem_empty i hi).elim
  | @cons F j r ρ ρ' hj hr hρ hjoin ih =>
    by_cases e : i = j
    · subst e
      rw [Finset.erase_insert hj]
      exact ⟨r, ρ, hr, hρ, hjoin⟩
    · obtain ⟨r₀, ρ₀, hr₀, hρ₀, hj₀⟩ := ih (Finset.mem_of_mem_insert_of_ne hi e)
      obtain ⟨hf, h1, h2⟩ := join_assoc' hjoin hj₀
      obtain ⟨ρ₂, h3, h4⟩ := join_assoc (join_comm h1) h2
      rw [Finset.erase_insert_of_ne (Ne.symm e)]
      exact ⟨r₀, ρ₂, hr₀, BigStar.cons (fun hm => hj (Finset.mem_of_mem_erase hm)) hr hρ₀ h3, h4⟩

end BigStar

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

variable {M}

theorem proof_step_node_empty {a : S.Act} {κ : S.R a → Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {h h' : W}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} {b : S.R a} (hstep : M.step a h = some O)
    (hmem : Res.mk ∅ (b, h') ∈ O) : M.Step (Tree.node a κ) h ∅ (κ b) h' :=
  ⟨a, κ, O, b, rfl, hstep, hmem, Finset.empty_subset _, ⟨s, hs, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

omit [Infinite 𝔸] in
theorem proof_lock_join_none {h : W} {s hs : W × Free ι} :
    Join ((h, (Free.none : Free ι)) : W × Free ι) s hs ↔ Join h s.1 hs.1 ∧ hs.2 = s.2 := by
  constructor
  · rintro ⟨hj, ⟨-, e⟩ | ⟨e1, e2⟩⟩
    · exact ⟨hj, e⟩
    · exact ⟨hj, e2.trans e1.symm⟩
  · rintro ⟨hj, e⟩
    exact ⟨hj, Or.inl ⟨rfl, e⟩⟩

omit [Infinite 𝔸] in
theorem proof_lock_join_some {h : W} {F : Finset ι} {g w : W × Free ι} :
    Join ((h, (Free.some F : Free ι)) : W × Free ι) g w ↔
      Join h g.1 w.1 ∧ g.2 = (Free.none : Free ι) ∧ w.2 = (Free.some F : Free ι) := by
  constructor
  · rintro ⟨hj, ⟨e, -⟩ | ⟨e1, e2⟩⟩
    · cases e
    · exact ⟨hj, e1, e2⟩
  · rintro ⟨hj, e1, e2⟩
    exact ⟨hj, Or.inr ⟨e1, e2⟩⟩

theorem proof_supp_free (F : Free ι) : supp (𝔸 := 𝔸) F = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

theorem proof_supp_lockState (w : W) (F : Free ι) : supp (𝔸 := 𝔸) (w, F) = supp w := by
  rw [supp_prod, proof_supp_free, Finset.union_empty]

theorem proof_supp_res_lockState {A : Type*} [Nominal 𝔸 A] (b : A) (w : W) (F : Free ι) :
    supp (𝔸 := 𝔸) (b, (w, F)) = supp (b, w) := by
  rw [supp_prod, supp_prod, supp_prod, proof_supp_free, Finset.union_empty]

theorem proof_res_lockState {A : Type*} [Nominal 𝔸 A] {B B₀ : Finset 𝔸} {b b₀ : A} {w w₀ : W}
    {F F₀ : Free ι} (h : Res.mk B (b, (w, F)) = Res.mk B₀ (b₀, (w₀, F₀))) :
    F = F₀ ∧ Res.mk B (b, w) = Res.mk B₀ (b₀, w₀) := by
  obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 h
  obtain ⟨hb, hw⟩ := Prod.mk.inj hπ
  obtain ⟨hw, hF⟩ := Prod.mk.inj hw
  refine ⟨hF, Res.mk_eq_mk.2 ⟨π, Prod.ext hb hw, fun a ha => hfix a ?_⟩⟩
  rw [proof_supp_res_lockState]
  exact ha

theorem proof_res_lockState' {A : Type*} [Nominal 𝔸 A] {B B₀ : Finset 𝔸} {b b₀ : A} {w w₀ : W}
    (F : Free ι) (h : Res.mk B (b, w) = Res.mk B₀ (b₀, w₀)) :
    Res.mk B (b, (w, F)) = Res.mk B₀ (b₀, (w₀, F)) := by
  obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 h
  obtain ⟨hb, hw⟩ := Prod.mk.inj hπ
  refine Res.mk_eq_mk.2 ⟨π, Prod.ext hb (Prod.ext hw rfl), fun a ha => hfix a ?_⟩
  rw [proof_supp_res_lockState] at ha
  exact ha

variable [DecidableEq ι]

omit [Infinite 𝔸] [DecidableEq ι] in
theorem proof_supports_upPost {s : Set 𝔸} {Q : Set (X × W)} (hQ : Supports s Q) :
    Supports s (upPost ι Q) :=
  supports_set fun _ hπ _ hp => ⟨Supports.smul_mem hQ hπ hp.1, hp.2⟩

theorem StepN.proof_lock_cases {ℒ : M.Locks ι} {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    {F : Finset ι} {B N : Finset 𝔸} {c' : Tree S.R X} {x' : W × Free ι}
    (h : (lockMachine ℒ).StepN (Tree.node a κ) (w, (Free.some F : Free ι)) B N c' x') :
    (∃ i b, ℒ.op a = some (.acq i) ∧ i ∈ F ∧ ℒ.ok a b ∧ c' = κ b ∧
        x' = (w, (Free.some (F.erase i) : Free ι)) ∧ B = ∅) ∨
      (∃ i b, ℒ.op a = some (.rel i) ∧ ℒ.ok a b ∧ c' = κ b ∧
        x' = (w, (Free.some (insert i F) : Free ι)) ∧ B = ∅) ∨
      (ℒ.op a = none ∧ ∃ w', x' = (w', (Free.some F : Free ι)) ∧
        M.StepN (Tree.node a κ) w B N c' w') := by
  obtain ⟨a', κ', O, b, e, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩ := h
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  change lockStep ℒ a _ (ℒ.op a) = some O at hstep
  cases hop : ℒ.op a with
  | none =>
    rw [hop] at hstep
    cases e : M.step a w with
    | none =>
      simp only [lockStep, e, Option.map_none] at hstep
      cases hstep
    | some O₀ =>
      simp only [lockStep, e, Option.map_some] at hstep
      obtain rfl := Option.some.inj hstep
      obtain ⟨B₀, b₀, w₀, hmem₀, heq⟩ := hmem
      obtain ⟨w', F'⟩ := x'
      obtain ⟨rfl, heq'⟩ := proof_res_lockState heq
      refine Or.inr (Or.inr ⟨rfl, w', rfl, a, κ, O₀, b, rfl, e, heq' ▸ hmem₀, ?_, hav, ?_, rfl,
        proof_supp_res_lockState b w' _⟩)
      · rwa [proof_supp_res_lockState] at hsub
      · rwa [proof_supp_lockState] at hdis
  | some o =>
    rw [hop] at hstep
    cases o with
    | acq i =>
      obtain rfl := Option.some.inj hstep
      obtain ⟨b₀, F₀, hF, hi, hok, e⟩ := hmem
      obtain rfl : F = F₀ := Free.some.inj hF
      obtain ⟨e', rfl⟩ := res_eq_empty e hsub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact Or.inl ⟨i, b, rfl, hi, hok, rfl, rfl, rfl⟩
    | rel i =>
      obtain rfl := Option.some.inj hstep
      obtain ⟨b₀, F₀, hF, hok, e⟩ := hmem
      obtain rfl : F = F₀ := Free.some.inj hF
      obtain ⟨e', rfl⟩ := res_eq_empty e hsub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact Or.inr (Or.inl ⟨i, b, rfl, hok, rfl, rfl, rfl⟩)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_lockMachine_step_ne_none {ℒ : M.Locks ι} {a : S.Act} {w : W} {F : Free ι}
    (h : ℒ.op a = none → M.step a w ≠ none) : (lockMachine ℒ).step a (w, F) ≠ none := by
  change lockStep ℒ a _ (ℒ.op a) ≠ none
  cases hop : ℒ.op a with
  | none =>
    cases e : M.step a w with
    | none => exact (h hop e).elim
    | some O =>
      simp only [lockStep, e, Option.map_some]
      exact Option.some_ne_none _
  | some o =>
    cases o with
    | acq i => exact Option.some_ne_none _
    | rel i => exact Option.some_ne_none _

theorem PersInv.proof_lockSafe (ℒ : M.Locks ι) {J : Tree S.R X → W → Prop} (hJ : M.PersInv J)
    {Q : Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hc : J c h)
    (hs : Supports (↑D : Set 𝔸) c)
    (hex : ∀ B x h', M.Exits c h B x h' → Disjoint B D → (x, h') ∈ Q) :
    (lockMachine ℒ).Safe (LockInv ℒ) D c (h, (Free.none : Free ι)) (fun _ => upPost ι Q) := by
  refine ⟨fun D c v => ∃ h, v = (h, (Free.none : Free ι)) ∧ J c h ∧
    Supports (↑D : Set 𝔸) c ∧ ∀ B x h', M.Exits c h B x h' → Disjoint B D → (x, h') ∈ Q,
    ⟨h, rfl, hc, hs, hex⟩, ?_⟩
  rintro D c _ ⟨h, rfl, hc, hs, hex⟩
  have alone : ∀ {a : S.Act} {κ : S.R a → Tree S.R X} {b : S.R a} {h' : W}
      {O : Set (Res 𝔸 (S.Ret a.kind × W))}, c = Tree.node a κ → M.step a h = some O →
      Res.mk ∅ (b, h') ∈ O → ∀ D' : Finset 𝔸, D ⊆ D' → Supports (↑D' : Set 𝔸) (κ b) →
      ∃ h₀, (h', (Free.none : Free ι)) = ((h₀, (Free.none : Free ι)) : W × Free ι) ∧
        J (κ b) h₀ ∧ Supports (↑D' : Set 𝔸) (κ b) ∧
        ∀ B x h'', M.Exits (κ b) h₀ B x h'' → Disjoint B D' → (x, h'') ∈ Q := by
    rintro a κ b h' O rfl hstep hmem D' hDD hs'
    have hst := proof_step_node_empty hs hstep hmem
    obtain ⟨h₀, hj₀, hc₀⟩ := hJ.frame hc (join_emp h) hst
    obtain rfl : h' = h₀ := join_func hj₀ (join_emp h₀)
    refine ⟨h', rfl, hc₀, hs', fun B x h'' hex' hd => ?_⟩
    have := hex (∅ ∪ B) x h'' (Exits.step hst hex')
      (by rw [Finset.empty_union]; exact hd.mono_right hDD)
    exact this
  refine ⟨hs, fun x e => ?_, ?_⟩
  · subst e
    exact ⟨hex ∅ x h (Exits.ret x h) (Finset.disjoint_empty_left _), rfl⟩
  · rintro ⟨s₀, sF⟩ ⟨hs₀, hsF⟩ ⟨g₀, gF⟩ ⟨w₀, wF⟩ ⟨F, ρ, γ, hF, hρ, hργ⟩ hj0 hg0
    obtain ⟨hj, rfl⟩ := proof_lock_join_none.1 hj0
    dsimp only at hF hργ hj
    subst hF
    obtain ⟨hg, rfl, rfl⟩ := proof_lock_join_some.1 hg0
    dsimp only at hg
    obtain ⟨fr, hfr, hw⟩ := join_assoc hj hg
    refine ⟨fun a κ e => proof_lockMachine_step_ne_none fun _ => hJ.safe hc hw e,
      fun B N c' x' hst hd => ?_⟩
    have hsup' := hst.supports hs
    have hD' : D ∪ N ⊆ D ∪ supp ((w₀, (Free.some F : Free ι)) : W × Free ι) ∪ N :=
      Finset.union_subset_union_left Finset.subset_union_left
    obtain ⟨a, κ, rfl⟩ : ∃ a κ, c = Tree.node a κ := by
      obtain ⟨a, κ, _, _, e, _⟩ := hst
      exact ⟨a, κ, e⟩
    rcases hst.proof_lock_cases with ⟨i, b, hop, hi, hok, rfl, rfl, rfl⟩ |
      ⟨i, b, hop, hok, rfl, rfl, rfl⟩ | ⟨hop, w', rfl, hst'⟩
    · -- acquire: the heap of the lock goes to the thread
      obtain ⟨r, ρ', hr, hρ', hrρ⟩ := hρ.proof_erase hi
      obtain ⟨s₀', h1, h2⟩ := join_assoc hrρ hργ
      obtain ⟨h₁, h3, h4⟩ := join_assoc' hj h2
      obtain ⟨O, hstep, hmem⟩ := ℒ.hacq a i hop b hok h r h₁ hr h3
      exact ⟨(h₁, Free.none), (s₀', (Free.some (F.erase i) : Free ι)),
        (hs₀, (Free.some (F.erase i) : Free ι)), ⟨F.erase i, ρ', γ, rfl, hρ', h1⟩,
        proof_lock_join_none.2 ⟨h4, rfl⟩, proof_lock_join_some.2 ⟨hg, rfl, rfl⟩,
        alone rfl hstep hmem _ (Finset.subset_union_left.trans hD') (supports_mono hD' hsup')⟩
    · -- release: a heap of the lock goes to the shared part
      obtain ⟨r, h'', hr, hj'', hall⟩ := ℒ.hrel a i hop h (hJ.safe hc (join_emp h) rfl)
      obtain ⟨O, hstep, hmem⟩ := hall b hok
      obtain ⟨s₁, h1, h2⟩ := join_assoc hj'' hj
      have hinv : ((s₁, (Free.some (insert i F) : Free ι)) : W × Free ι) ∈ LockInv ℒ := by
        by_cases hi : i ∈ F
        · obtain ⟨γ', h5, h6⟩ := join_swap hργ h1
          exact ⟨insert i F, ρ, γ', rfl, by rw [Finset.insert_eq_of_mem hi]; exact hρ, h6⟩
        · obtain ⟨ρ', h5, h6⟩ := join_assoc' h1 hργ
          exact ⟨insert i F, ρ', γ, rfl, BigStar.cons hi hr hρ h5, h6⟩
      exact ⟨(h'', Free.none), (s₁, (Free.some (insert i F) : Free ι)),
        (hs₀, (Free.some (insert i F) : Free ι)), hinv,
        proof_lock_join_none.2 ⟨h2, rfl⟩, proof_lock_join_some.2 ⟨hg, rfl, rfl⟩,
        alone rfl hstep hmem _ (Finset.subset_union_left.trans hD') (supports_mono hD' hsup')⟩
    · -- an action of the machine
      obtain ⟨h', hj', hc'⟩ := hJ.frame hc hw hst'.step
      obtain ⟨hs', h5, h6⟩ := join_assoc' hj' hfr
      refine ⟨(h', Free.none), (s₀, (Free.some F : Free ι)), (hs', (Free.some F : Free ι)),
        ⟨F, ρ, γ, rfl, hρ, hργ⟩, proof_lock_join_none.2 ⟨h5, rfl⟩, proof_lock_join_some.2 ⟨h6, rfl, rfl⟩,
        h', rfl, hc', supports_mono hD' hsup', fun B' x h'' hex' hd' => ?_⟩
      exact hex (B ∪ B') x h'' (Exits.step (hJ.step_alone hc hw hst'.step hj') hex')
        (Finset.disjoint_union_left.2 ⟨hd, hd'.mono_right
          (Finset.subset_union_left.trans Finset.subset_union_left)⟩)

theorem Triple.proof_lockSafe (ℒ : M.Locks ι) {J : Tree S.R X → W → Prop} (hJ : M.PersInv J)
    {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q) {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ⊆ D) {h : W} (hh : h ∈ P) (hc : J c h) :
    (lockMachine ℒ).Safe (LockInv ℒ) D c (h, (Free.none : Free ι)) (fun _ => upPost ι Q) :=
  hJ.proof_lockSafe ℒ hc hs fun B x h' hex hB => by
    obtain ⟨h₁, hj, hm⟩ := hT.exits hQ hh (join_emp h) hex
      (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hB.mono_right hsQ)
    obtain rfl := join_func (join_emp h₁) hj
    exact hm

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.BigStar.proof_smul {R : ι → Set W} (hR : ∀ (π : FinPerm 𝔸) (i : ι) (r : W), r ∈ R i → π • r ∈ R i)
    {F : Finset ι} {ρ : W} (h : BigStar R F ρ) (π : FinPerm 𝔸) : BigStar R F (π • ρ) := by
  induction h with
  | nil =>
    rw [NomSepAlg.smul_emp]
    exact BigStar.nil
  | cons hi hr _ hj ih => exact BigStar.cons hi (hR π _ _ hr) ih (NomSepAlg.join_smul π hj)

theorem proof_supports_lockInv {ℒ : M.Locks ι} (hcl : ℒ.Closed) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (LockInv ℒ) :=
  supports_set fun π _ _ ⟨F, ρ, γ, hF, hρ, hj⟩ =>
    ⟨F, π • ρ, π • γ, hF, hρ.proof_smul hcl.R_smul π, NomSepAlg.join_smul π hj⟩

theorem proof_lockMachine_equivariant {ℒ : M.Locks ι} (hE : M.Equivariant) (hcl : ℒ.Closed) :
    (lockMachine ℒ).Equivariant := by
  rintro π a ⟨w, F⟩
  change lockStep ℒ (π • a) (π • w, F) (ℒ.op (π • a)) =
    (lockStep ℒ a (w, F) (ℒ.op a)).map fun O => (π • ·) '' O
  rw [hcl.op_smul]
  cases hop : ℒ.op a with
  | none =>
    simp only [lockStep]
    rw [hE π a w]
    cases M.step a w with
    | none => rfl
    | some O =>
      simp only [Option.map_some]
      congr 1
      ext o
      constructor
      · rintro ⟨B, b, w', ⟨o₀, ho₀, e⟩, rfl⟩
        obtain ⟨B₀, ⟨b₀, w₀⟩, rfl⟩ : ∃ B₀ p, o₀ = Res.mk B₀ p :=
          Res.ind (motive := fun o => ∃ B p, o = Res.mk B p) (fun B x => ⟨B, x, rfl⟩) o₀
        exact ⟨Res.mk B₀ (b₀, (w₀, F)), ⟨B₀, b₀, w₀, ho₀, rfl⟩, proof_res_lockState' F e⟩
      · rintro ⟨_, ⟨B₀, b₀, w₀, ho₀, rfl⟩, rfl⟩
        exact ⟨B₀.map π.toEmbedding, π • b₀, π • w₀, ⟨_, ho₀, rfl⟩, rfl⟩
  | some o =>
    cases o with
    | acq i =>
      simp only [lockStep, Option.map_some]
      congr 1
      ext o
      constructor
      · rintro ⟨b, F₀, hF, hi, hok, rfl⟩
        refine ⟨Res.mk ∅ ((π⁻¹ • b : S.Ret a.kind), (w, (Free.some (F₀.erase i) : Free ι))),
          ⟨π⁻¹ • b, F₀, hF, hi, (hcl.ok_smul π a (π⁻¹ • b)).1 ?_, rfl⟩, ?_⟩
        · rwa [smul_inv_smul]
        · show Res.mk _ ((π • π⁻¹ • b : S.Ret a.kind), (π • w, (Free.some (F₀.erase i) : Free ι))) = _
          rw [smul_inv_smul, Finset.map_empty]
      · rintro ⟨_, ⟨b, F₀, hF, hi, hok, rfl⟩, rfl⟩
        exact ⟨π • b, F₀, hF, hi, (hcl.ok_smul π a b).2 hok, by
          show Res.mk (Finset.map π.toEmbedding ∅) _ = _
          rw [Finset.map_empty]
          rfl⟩
    | rel i =>
      simp only [lockStep, Option.map_some]
      congr 1
      ext o
      constructor
      · rintro ⟨b, F₀, hF, hok, rfl⟩
        refine ⟨Res.mk ∅ ((π⁻¹ • b : S.Ret a.kind), (w, (Free.some (insert i F₀) : Free ι))),
          ⟨π⁻¹ • b, F₀, hF, (hcl.ok_smul π a (π⁻¹ • b)).1 ?_, rfl⟩, ?_⟩
        · rwa [smul_inv_smul]
        · show Res.mk _ ((π • π⁻¹ • b : S.Ret a.kind), (π • w, (Free.some (insert i F₀) : Free ι))) = _
          rw [smul_inv_smul, Finset.map_empty]
      · rintro ⟨_, ⟨b, F₀, hF, hok, rfl⟩, rfl⟩
        exact ⟨π • b, F₀, hF, (hcl.ok_smul π a b).2 hok, by
          show Res.mk (Finset.map π.toEmbedding ∅) _ = _
          rw [Finset.map_empty]
          rfl⟩

omit [Infinite 𝔸] [DecidableEq ι] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem proof_parPost_upPost {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} :
    parPost 𝔸 (upPost ι Q₁) (upPost ι Q₂) ⊆ upPost ι (parPost 𝔸 Q₁ Q₂) := by
  rintro ⟨⟨x, y⟩, ⟨k, F⟩⟩ ⟨⟨k₁, F₁⟩, ⟨k₂, F₂⟩, ⟨hjk, hF⟩, ⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩
  dsimp only at hjk hF m₁ e₁ m₂ e₂
  refine ⟨⟨k₁, k₂, hjk, m₁, m₂⟩, ?_⟩
  rcases hF with ⟨-, e⟩ | ⟨-, e⟩
  · exact e.trans e₂
  · exact e.trans e₁

theorem Locks.proof_inter_triple (ℒ : M.Locks ι) (hcl : ℒ.Closed) (hE : M.Equivariant)
    (𝒮 : (lockMachine ℒ).Sched) {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (hT₁ : M.Triple c₁ P₁ Q₁)
    (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁)
    (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hJ₁ : ∀ h ∈ P₁, J c₁ h) (hL₂ : ∀ h ∈ P₂, L c₂ h) :
    (lockMachine ℒ).Triple (𝒮.inter c₁ c₂) (star (up ι (star P₁ P₂)) (LockInv ℒ))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv ℒ)) := by
  have hQ : Supports (↑(sQ₁ ∪ sQ₂) : Set 𝔸) (upPost ι (parPost 𝔸 Q₁ Q₂)) := by
    rw [Finset.coe_union]
    exact proof_supports_upPost (supports_parPost hQ₁ hQ₂)
  refine Safe.triple (proof_lockMachine_equivariant hE hcl) (proof_supports_lockInv hcl) hQ ?_
  rintro ⟨k, F⟩ ⟨⟨h₁, h₂, hh₁, hh₂, hj⟩, hF⟩
  dsimp only at hj hF
  subst hF
  refine ⟨s₁ ∪ s₂ ∪ (sQ₁ ∪ sQ₂), Safe.conseq (Safe.inter 𝒮 monotone_const monotone_const
    (hT₁.proof_lockSafe ℒ hJ hQ₁ (supports_mono ?_ hs₁) ?_ hh₁ (hJ₁ _ hh₁))
    (hT₂.proof_lockSafe ℒ hL hQ₂ (supports_mono ?_ hs₂) ?_ hh₂ (hL₂ _ hh₂))
    (proof_lock_join_none.2 ⟨hj, rfl⟩)) fun _ => proof_parPost_upPost⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_right

section Family

omit [DecidableEq ι] in
theorem proof_famOp_acq {acq rel : ι → S.Act} (hi : Function.Injective acq) {a : S.Act} {i : ι} :
    famOp acq rel a = some (.acq i) ↔ a = acq i := by
  unfold famOp
  split_ifs with h h'
  · constructor
    · intro e
      have e' : Classical.choose h = i := by
        injection e with e
        injection e
      rw [← e']
      exact Classical.choose_spec h
    · intro e
      have := hi ((Classical.choose_spec h).symm.trans e)
      rw [this]
  · exact ⟨fun e => by (injection e with e; cases e), fun e => (h ⟨i, e⟩).elim⟩
  · exact ⟨fun e => by (cases e), fun e => (h ⟨i, e⟩).elim⟩

omit [DecidableEq ι] in
theorem proof_famOp_rel {acq rel : ι → S.Act} (hr : Function.Injective rel)
    (hne : ∀ i j, acq i ≠ rel j) {a : S.Act} {i : ι} :
    famOp acq rel a = some (.rel i) ↔ a = rel i := by
  unfold famOp
  split_ifs with h h'
  · have ⟨j, hj⟩ := h
    exact ⟨fun e => by (injection e with e; cases e), fun e => (hne j i (hj.symm.trans e)).elim⟩
  · constructor
    · intro e
      have e' : Classical.choose h' = i := by
        injection e with e
        injection e
      rw [← e']
      exact Classical.choose_spec h'
    · intro e
      have := hr ((Classical.choose_spec h').symm.trans e)
      rw [this]
  · exact ⟨fun e => by (cases e), fun e => (h' ⟨i, e⟩).elim⟩

omit [DecidableEq ι] in
theorem proof_famOp_none {acq rel : ι → S.Act} {a : S.Act} :
    famOp acq rel a = none ↔ (∀ i, a ≠ acq i) ∧ ∀ i, a ≠ rel i := by
  unfold famOp
  split_ifs with h h'
  · exact ⟨fun e => by (cases e), fun ⟨h1, _⟩ => (h1 _ (Classical.choose_spec h)).elim⟩
  · exact ⟨fun e => by (cases e), fun ⟨_, h2⟩ => (h2 _ (Classical.choose_spec h')).elim⟩
  · exact ⟨fun _ => ⟨fun i e => h ⟨i, e⟩, fun i e => h' ⟨i, e⟩⟩, fun _ => rfl⟩

omit [DecidableEq ι] in
theorem proof_famOk_acq {acq rel : ι → S.Act} {okA : ∀ i, S.R (acq i) → Prop}
    {okR : ∀ i, S.R (rel i) → Prop} (hi : Function.Injective acq) (hne : ∀ i j, acq i ≠ rel j)
    {i : ι} {b : S.R (acq i)} : famOk acq rel okA okR (acq i) b ↔ okA i b := by
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨b', hb, hok⟩ := h i rfl
    obtain rfl := eq_of_heq hb
    exact hok
  · intro h
    refine ⟨fun j e => ?_, fun j e => (hne i j e).elim⟩
    obtain rfl := hi e
    exact ⟨b, HEq.rfl, h⟩

omit [DecidableEq ι] in
theorem proof_famOk_rel {acq rel : ι → S.Act} {okA : ∀ i, S.R (acq i) → Prop}
    {okR : ∀ i, S.R (rel i) → Prop} (hr : Function.Injective rel) (hne : ∀ i j, acq i ≠ rel j)
    {i : ι} {b : S.R (rel i)} : famOk acq rel okA okR (rel i) b ↔ okR i b := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨b', hb, hok⟩ := h i rfl
    obtain rfl := eq_of_heq hb
    exact hok
  · intro h
    refine ⟨fun j e => (hne j i e.symm).elim, fun j e => ?_⟩
    obtain rfl := hr e
    exact ⟨b, HEq.rfl, h⟩

end Family

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.Fam.proof_smul_mem_sat {A : Type*} [MulAction (FinPerm 𝔸) A] {𝓟 : Fam 𝔸 A W}
    {π : FinPerm 𝔸} (h𝓟 : π • 𝓟 = 𝓟) {e : A} (he : π • e = e) {r : W} (hr : r ∈ 𝓟.sat e) :
    π • r ∈ 𝓟.sat e := by
  have h1 : π⁻¹ • e = e := by rw [inv_smul_eq_iff, he]
  have h2 : π • r ∈ (π • 𝓟).sat e := by
    rw [Fam.smul_sat, h1]
    exact Set.smul_mem_smul_set hr
  rwa [h𝓟] at h2

theorem Sched.proof_lock_step (𝒮 : M.Sched) (ℒ : M.Locks ι) (h : ℒ.op 𝒮.ch = none)
    (x : W × Free ι) :
    (lockMachine ℒ).step 𝒮.ch x =
      some {o | o = Res.mk ∅ (𝒮.l, x) ∨ o = Res.mk ∅ (𝒮.r, x)} := by
  change lockStep ℒ 𝒮.ch x (ℒ.op 𝒮.ch) = _
  rw [h]
  simp only [lockStep, 𝒮.step_eq, Option.map_some]
  congr 1
  ext o
  constructor
  · rintro ⟨B, b, w', hm | hm, rfl⟩
    · exact Or.inl (proof_res_lockState' x.2 hm)
    · exact Or.inr (proof_res_lockState' x.2 hm)
  · rintro (rfl | rfl)
    · exact ⟨∅, 𝒮.l, x.1, Or.inl rfl, rfl⟩
    · exact ⟨∅, 𝒮.r, x.1, Or.inr rfl, rfl⟩

section Ghost

variable {𝔸 A W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]
  {𝓟 : Fam 𝔸 A W} {e : A}

theorem proof_inhale_lock {b : A} {h r h' : W} (he : supp (𝔸 := 𝔸) e ⊆ supp 𝓟)
    (hrn : supp (𝔸 := 𝔸) r ⊆ supp 𝓟) (hb : b = e) (hr : r ∈ 𝓟.sat e) (hj : Join h r h') :
    Res.mk ∅ (b, h') ∈ inhaleSet 𝓟 h := by
  have hempty : supp (𝔸 := 𝔸) (e, r) \ supp 𝓟 = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, supp_prod]
    exact Finset.union_subset he hrn
  exact ⟨e, r, h', hr, hj, hempty.symm ▸ Finset.disjoint_empty_left _, by rw [hempty, hb]⟩

theorem proof_exhale_lock (hW1 : NomSepAlg.W1 𝔸 W) (hdet : 𝓟.Determinate)
    (hone : ∀ a p, p ∈ 𝓟.sat a → a = e) (h : W) (h0 : orFault (exhaleSet 𝓟 h) ≠ none) :
    ∃ r h'', r ∈ 𝓟.sat e ∧ Join h'' r h ∧
      ∀ b, b = e → ∃ O, orFault (exhaleSet 𝓟 h) = some O ∧ Res.mk ∅ (b, h'') ∈ O := by
  obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := orFault_ne_none h0
  obtain rfl := hone a₁ p₁ hp₁
  refine ⟨p₁, h₁, hp₁, hj₁, fun b hb => ⟨{Res.mk ∅ (b, h₁)}, ?_, rfl⟩⟩
  rw [exhaleSet_eq hdet hj₁ hp₁ hW1, orFault_singleton, hb]

end Ghost

end Machine

end SSA
