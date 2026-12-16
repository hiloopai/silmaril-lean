module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Peer

/-!
# Boundaries without a name-preservation guard

Adapted from Krishnaswami’s `PoolLoopCong4`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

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

abbrev Allowed (J : Set (A × Part 𝔸 W Fml)) (D : Finset 𝔸) (τ : A → A') :=
  {v ∈ J | supp v.1 ⊆ D ∪ supp (τ v.1) ∪ supp v.2}

abbrev Invariant (D : Finset 𝔸) (F : E.Q → Prop) :=
  ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q)

abbrev here (E : Env 𝔸 W Fml Y) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y) (t : 𝔸)
    (w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (p g : Part 𝔸 W Fml) (q : E.Q) : GState S E A :=
  (D, Cfg.one σ.toTbl t w p (σ.tok.val t), ((σ.sansD16 t, g, q), false))

variable (H : Square M sem J J' sd c c' τ)
  (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

scoped instance : MulAction (FinPerm 𝔸) (Choose M sem E J c τ F).Q :=
  Env.gateMulAction (E.guess M sem (fun z => GoesD16 J c τ (Sum.map id τ z)) F) _

include H hB

theorem grow {U : Finset 𝔸} (h : D ⊆ U) :
    BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R U σ q a b p :=
  ⟨hB.sub.trans h, hB.base.trans h, hB.thr, hB.known, hB.good, hB.eq,
    H.hJ _ _ h hB.memL, H.hJ' _ _ h hB.memR, hB.supL.mono (Finset.coe_subset.mpr h),
    hB.supR.mono (Finset.coe_subset.mpr h)⟩

theorem safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  Machine.SafeDRev.dagger H.hcs H.hc hB.base hB.supL hB.memL

theorem good : GoodRev M sem D (σ.setThr t (Tree.dagger c a) p) (E.part q) :=
  GoodRev.setThr (hB.good.mono hB.sub) hB.thr (safe H hB) (Finset.Subset.refl D) (stopOk_empty _)

theorem rounds_prefix (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (F : E.Q → Prop) {u} (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Peer S E) (fl : Bool),
      (sys M sem (E.loop M sem c F)).Reach (here E D σ t (Tree.rounds c m a) p g₁ q)
        (D₁, τ₁, (x₁, fl)) ∧ FRelRev M sem E (Tree.go c) u (D₁, τ₁, x₁) := by
  have fr := split_frelD16 (M := M) (d := Tree.go c) hB.thr hB.good.fits hside hB.ids
    (Tree.ret (Sum.inr a)) (by rw [Tree.go_inr]; exact good H hB)
  rw [Tree.go_inr] at fr
  have h := loop_prefixD16 (M := M) H.hW (Q := fun D => sumPost Set.univ (Machine.namesPost J D))
    (σ₁ := Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t))
    (x := (σ.sansD16 t, g₁, q)) (FMap.val_single_self _ _)
    (goodQ_oneD16 (split_fitsD16 hB.thr hB.good.fits hside _)
      (Machine.safeD_retRev (Machine.supports_ret_inr.mpr hB.supL) hB.memL))
    (Cfg.one_outD16 _ _ _ _ _) fr (safe H hB) F false hr
  simp only [Cfg.setThr_oneD16] at h
  exact h

theorem roundKnown {B : Type u} [Nominal 𝔸 B] {d : B → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ B)}
    (hcs : FunSupports (↑sd : Set 𝔸) d) (hF : Invariant sd F)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ B)} (hw : Supports (↑D : Set 𝔸) w) :
    Known (E.loop M sem d F) D (Cfg.one σ.toTbl t w p (σ.tok.val t))
      ((σ.sansD16 t, g₁, q), false) := by
  have f : Invariant D F := fun π hπ => hF π fun k hk => hπ k (hB.base hk)
  exact ⟨((hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem hcs.resume hB.base f).gate
    (fun π hπ q hq => f π hπ q.2.2 hq), hB.sup_one hw, fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl⟩

theorem pausedNamed (hF : Invariant sd F) : (Choose M sem E ∅ c τ F).Named D := by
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

omit H hB [Nominal 𝔸 A] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
theorem resumeReach {u v : GState S E A} (hr : (sys M sem (E.loop M sem c F)).Reach u v) :
    (W3r M sem E (Tree.go c)).joined.Reach (u.1, u.2.1, u.2.2.1) (v.1, v.2.1, v.2.2.1) := by
  obtain ⟨_, r, rfl⟩ := (gate_sim (E₀ := E.resume M sem (Tree.go c) F) _).reach rfl hr
  exact reach_resume_iff.mp r

end Proofs

end SSA.Pool.UniformSwap
