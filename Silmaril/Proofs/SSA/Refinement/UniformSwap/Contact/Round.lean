module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Boundary

/-!
# Reach the first mark using validity on runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

/-- Progress with a real external mark, or a complete target run. -/
abbrev Advances (_H : RunSquare M sem J J' sd c c' τ) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (D_R : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y) (q : E.Q) : Prop :=
    (sys M sem E).Inf (D_R, σ, q) ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2)

variable (H : RunSquare M sem J J' sd c c' τ)
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

section Boundary

include H hB

theorem enlarged {U : Finset 𝔸} (h : D ⊆ U) :
    BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R U σ q a b p :=
  ⟨hB.sub.trans h, hB.base.trans h, hB.thr, hB.known, hB.sound, hB.eq,
    H.hJ _ _ h hB.memL, H.hJ' _ _ h hB.memR, hB.supL.mono (Finset.coe_subset.mpr h),
    hB.supR.mono (Finset.coe_subset.mpr h)⟩

theorem round_known {B : Type u} [Nominal 𝔸 B] {d : B → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ B)}
    (hcs : FunSupports (↑sd : Set 𝔸) d) (hF : Invariant sd F)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ B)} (hw : Supports (↑D : Set 𝔸) w) :
    Known (E.loop M sem d F) D (Cfg.one σ.toTbl t w p (σ.tok.val t))
      ((σ.sansD16 t, g₁, q), false) := by
  have f : Invariant D F := fun π hπ => hF π fun k hk => hπ k (hB.base hk)
  exact ⟨((hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem hcs.resume hB.base f).gate
    (fun π hπ q hq => f π hπ q.2.2 hq), hB.sup_one hw, fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl⟩

theorem paused_named (hF : Invariant sd F) : (Choose M sem E ∅ c τ F).Named D := by
  have f : Invariant D F := fun π hπ => hF π fun k hk => hπ k (hB.base hk)
  apply Env.Named.gate _ (fun π hπ (q : Peer S E) hq => f π hπ q.2.2 hq)
  apply (hB.known.env.mono hB.sub).guess H.hW H.hM H.hE H.hI H.hsem _ _ f
  · rintro π hπ (y | a) r u h
    · change u = Tree.ret y at h
      rw [Sum.smul_inl, h, Tree.smul_ret]
      rfl
    · obtain ⟨_, _, no, _⟩ := h
      exact no.elim
  · rintro (y | a) r u h s hs hz hr
    · change u = Tree.ret y at h
      subst u
      exact supports_ret_selfD16 fun π hπ => Sum.inl.inj ((supports_iff_supp.mpr hz) π hπ)
    · obtain ⟨_, _, no, _⟩ := h
      exact no.elim

theorem source_rounds (n : ℕ) :
    ValidRuns M sem (fun U => sumPost Set.univ (Machine.namesPost J U)) (fun _ => ∅) D
      (Tree.rounds c n a) p :=
  ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n hB.base hB.supL hB.memL

-- The finite comparison pulls absence of faults back from the target
-- even when its siblings have no threadwise validity certificate.
private theorem sound_source : Sound M sem E (D, σ.setThr t (Tree.dagger c a) p, q) := by
  have valid := H.toUnifHypR.valid_dagger hB.base hB.supL hB.memL
  have cmp := showsFin_unif_runs H.toUnifHypR H.round hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at cmp
  obtain ⟨_, _, _, fits⟩ := replace_start hB.thr hB.fits
  refine cmp.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) valid
    (FMap.val_insert_self _ _ _) ((hB.known.mono hB.sub).setThr hB.thr valid.sup)
    (fits _).2 (stopOk_empty _) ?_
  rw [Cfg.setThr_setThr, Cfg.setThr_self hB.thr]
  exact hB.sound.mono hB.sub

end Boundary

/-- Every sufficiently long batch can postpone resumption until after a mark. -/
theorem ready (H : RunSquare M sem J J' sd c c' τ)
    (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) :
    ∃ n, ∀ m ≥ n, (sys M sem (E.loop M sem c fun _ => False)).Inf
      (here E D σ t (Tree.rounds c m a) p g₁ q) := by
  -- the pool of `c`: up to the first marked move, a run of the one thread with `n` rounds
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  let F := fun _ : E.Q => False
  have fr := split_frel_of (I := Sound M sem E) (d := Tree.go c) hB.thr hB.fits hside hB.ids
    (Tree.ret (Sum.inr a)) (by rw [Tree.go_inr]; exact sound_source H hB)
  rw [Tree.go_inr] at fr
  have en := (hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem H.hcs.resume hB.base
    (F := F) (fun _ _ _ h => h)
  have val := validRuns_dagger_lift H.hW H.hM H.hE H.hI H.hsem
    (H.toUnifHypR.valid_dagger hB.base hB.supL hB.memL)
  have begin := val.valid H.hW (Finset.Subset.refl D) (hB.start_of en (hB.sup_state hside))
    (stopOk_empty _) (split_fitsD16 hB.thr hB.fits hside _)
  have paths := loop_prefix_runs H.hW (σ₁ := Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t))
    (x := (σ.sansD16 t, g₁, q)) (FMap.val_single_self _ _) fr F (by rw [Cfg.setThr_oneD16]; exact begin)
    false hr
  simp only [Cfg.setThr_oneD16] at paths
  obtain ⟨n, hn⟩ := paths
  refine ⟨n, ?_⟩
  intro m hmle
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn m hmle
  obtain ⟨bm, ⟨D₂, τ₂, x₂⟩, hv₂, hbm, hR₂⟩ := (resume_split_sound H.hW).move _ _ _ _ hR₁ hm
  obtain rfl : bm = true := hbm rfl
  have hmG : (sys M sem (E.loop M sem c fun _ => False)).move (D₁, τ₁, (x₁, b₁)) true
      (D₂, τ₂, (x₂, true)) := by
    have h := gate_m (M := M) (sem := sem) (d := Tree.go c) (F := fun _ : E.Q => False)
      (ok := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => (fun _ : E.Q => False) x.2.2)
      b₁ hv₂
    rwa [Bool.or_true] at h
  have hiR : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (D₂, τ₂, x₂) :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 ((resume_split_sound H.hW).inf hR₂ hi₂))
  have hiG : (sys M sem (E.loop M sem c fun _ => False)).Inf (D₂, τ₂, (x₂, true)) :=
    (gate_open _).inf rfl hiR
  exact Sys.Inf.of_reach hrτ (Sys.Inf.of_move hmG hiG)

/-- Read a raised gate flag back as an actual marked observer move. -/
theorem read_mark (H : RunSquare M sem J J' sd c c' τ)
    (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {n : ℕ} {w₁ : GState S E A'}
    (hVw : (sys M sem (E.loop M sem c' fun _ => False)).Reach
      (here E D σ t (Tree.rounds c' n b) p g₁ q) w₁) (hflw : w₁.2.2.2 = true) :
    ∃ s₁ s₂ s₃, (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
      (sys M sem E).Reach s₂ s₃ ∧ BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) s₃ := by
  obtain ⟨m₁, m₂, hr1, hmm, hr2⟩ := gate_marked hVw rfl hflw
  obtain ⟨s₁, hs₁, hB₁⟩ :=
    (resume_merge H.hW H.hM).reach (hB.brelR hside n) (reach_resume_iff.1 hr1)
  have hmm' : (W3r M sem E (Tree.go c')).m m₁ true m₂ := by
    rw [sys_resume] at hmm
    have h2 : ((W3r M sem E (Tree.go c')).b m₁ m₂ ∧ (true = true → False)) ∨
        (W3r M sem E (Tree.go c')).m m₁ true m₂ := hmm
    exact h2.resolve_left fun h' => h'.2 rfl
  obtain ⟨bm', s₂, hs₂, hbm', hB₂⟩ := (resume_merge H.hW H.hM).move _ _ _ _ hB₁ hmm'
  obtain rfl : bm' = true := hbm' rfl
  obtain ⟨s₃, hs₃, hB₃⟩ := (resume_merge H.hW H.hM).reach hB₂ (reach_resume_iff.1 hr2)
  exact ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hB₃⟩

theorem infs_of_advances (H : RunSquare M sem J J' sd c c' τ)
    (advance : ∀ {D_R D σ q a b p},
      BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p →
      (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q) → Advances H E t D_R σ q)
    {D : Finset 𝔸} {a : A} {b : A'}
    {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : τ a = b) (hmL : (a, p) ∈ Machine.namesPost J D) (hmR : (b, p) ∈ J' D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q := by
  have val := H.toUnifHypR.valid_dagger' hsd hb hmR
  have hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D D
      (Cfg.one T t (Tree.dagger c' b) p o) q a b p :=
    ⟨Finset.Subset.refl D, hsd, FMap.val_single_self _ _, hK.known val.sup,
      (val.valid H.hW (Finset.Subset.refl D) hK (stopOk_empty _) (fits_one_iff.mp hF)).sound,
      heq, hmL, hmR, ha, hb⟩
  have hi' : (sys M sem E).Inf
      (D, (Cfg.one T t (Tree.dagger c' b) p o).setThr t (Tree.dagger c a) p, q) := by
    rw [Cfg.setThr_oneD16]
    exact hi
  show (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c' b) p o, q)
  refine ⟨fun s => (sys M sem E).Inf s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
      (p₂ : Part 𝔸 W Fml),
      (sys M sem E).Reach s s₃ ∧ BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
        (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2),
    Or.inr ⟨_, _, _, _, _, Sys.Reach.refl _, hB, hi'⟩, ?_⟩
  rintro s (hs | ⟨s₃, D₂, a₂, b₂, p₂, hr, hB₂, hi₂⟩)
  · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
    exact ⟨s₁, s₂, h1, h2, Or.inl h3⟩
  · rcases advance hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, a₃, b₃, p₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2, Or.inr ⟨s₃', _, _, _, _, h3, hB₃, hi₃⟩⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
