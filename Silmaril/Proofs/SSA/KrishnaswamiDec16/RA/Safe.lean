module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Safe.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) {X : Type} [Nominal 𝔸 X]

variable {MR semR}

section Basic

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeDF.proof_mono {R R' : RSafeRel 𝔸 S Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V c p)
    (hF : RSafeDF MR semR R Q Sp D V c p) : RSafeDF MR semR R' Q Sp D V c p where
  sup := hF.sup
  view := hF.view
  ret := hF.ret
  stop := hF.stop
  base k v κ e g m hj := by
    obtain ⟨hnf, hst⟩ := hF.base k v κ e g m hj
    refine ⟨hnf, fun B b V' m' hs hd => ?_⟩
    obtain ⟨p', hj', hr⟩ := hst B b V' m' hs hd
    exact ⟨p', hj', hR _ _ _ _ _ _ hr⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
    exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
      ⟨hR _ _ _ _ _ _ (h a ha).1, fun pp' hpp => hR _ _ _ _ _ _ ((h a ha).2 pp' hpp)⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' => hR _ _ _ _ _ _ (h Va pq hpq p' hp')⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, hR _ _ _ _ _ _ h⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => hR _ _ _ _ _ _ (h ℓ hl p' hp')⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
      hR _ _ _ _ _ _ (h Vl pR hpR p₁ p' h1 h2)⟩
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => hR _ _ _ _ _ _ (h p' hp')⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' => hR _ _ _ _ _ _ (h Vl pR hpR p' hp')⟩

theorem RSafeD.proof_unfold (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeDF MR semR (RSafeD MR semR) Q Sp D V c p := by
  obtain ⟨R, hR, hstep⟩ := hs
  exact (hstep Q Sp D V c p hR).proof_mono fun Q Sp D V c p hr => ⟨R, hr, hstep⟩

theorem RSafeD.proof_coind {R : RSafeRel 𝔸 S Mem Fml X}
    (hstep : ∀ Q Sp D V c p, R Q Sp D V c p → RSafeDF MR semR R Q Sp D V c p)
    (h : R Q Sp D V c p) : RSafeD MR semR Q Sp D V c p :=
  ⟨R, h, hstep⟩

end Basic

section Leaves

variable {R : RSafeRel 𝔸 S Mem Fml X} {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}

theorem proof_rSafeDF_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ Q D) :
    RSafeDF MR semR R Q Sp D V (Tree.ret x) p where
  sup := hx
  view := hV
  ret _ e := Tree.ret_inj e ▸ hm
  stop κ e := (Tree.ret_ne_node _ _ κ e).elim
  base _ _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  fork _ _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  join _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  detach _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  newlock _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  acquire _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  release _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  destroy _ κ e := (Tree.ret_ne_node _ _ κ e).elim

theorem proof_rSafeDF_bot (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    RSafeDF MR semR R Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p where
  sup π _ := Tree.smul_bot π
  view := hV
  ret x e := (Tree.bot_ne_ret x e).elim
  stop κ e := (Tree.bot_ne_node _ κ e).elim
  base _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  fork _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  join _ κ e := (Tree.bot_ne_node _ κ e).elim
  detach _ κ e := (Tree.bot_ne_node _ κ e).elim
  newlock _ κ e := (Tree.bot_ne_node _ κ e).elim
  acquire _ κ e := (Tree.bot_ne_node _ κ e).elim
  release _ κ e := (Tree.bot_ne_node _ κ e).elim
  destroy _ κ e := (Tree.bot_ne_node _ κ e).elim

end Leaves

section Weaken

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeD.proof_rel (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hs : RSafeD MR semR Q Sp D V c p) (hD : r D D')
    (hQ : ∀ D₁ D₂, r D₁ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, r D₁ D₂ → Sp D₁ ⊆ Sp' D₂) :
    RSafeD MR semR Q' Sp' D' V c p := by
  refine RSafeD.proof_coind (R := fun Q' Sp' D' V c p => ∃ (Q : RPostQ 𝔸 Mem Fml X)
      (Sp : RPostS 𝔸 Mem Fml) (D : Finset 𝔸), r D D' ∧
      (∀ D₁ D₂, r D₁ D₂ → Q D₁ ⊆ Q' D₂) ∧ (∀ D₁ D₂, r D₁ D₂ → Sp D₁ ⊆ Sp' D₂) ∧
      RSafeD MR semR Q Sp D V c p) ?_ ⟨Q, Sp, D, hD, hQ, hSp, hs⟩
  rintro Q' Sp' D' V c p ⟨Q, Sp, D, hD, hQ, hSp, hs⟩
  have hF := hs.proof_unfold
  have hDD := hsub D D' hD
  exact
    { sup := supports_mono hDD hF.sup
      view := hF.view.trans hDD
      ret := fun x e => hQ D D' hD (hF.ret x e)
      stop := fun κ e => hSp D D' hD (hF.stop κ e)
      base := fun k v κ e g m hj => by
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g m hj
        refine ⟨hnf, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep (hd.mono_right hDD)
        exact ⟨p', hj', Q, Sp, _, hun _ _ _ (hun _ _ _ hD), hQ, hSp, hr⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        refine ⟨hP, pc, pp, hpc, hj, fun a ha => ?_⟩
        have ha' : a ∉ D := fun h' => ha (hDD h')
        exact ⟨⟨_, _, _, hins _ _ a hD, fun _ _ _ => Set.Subset.rfl,
            fun _ _ _ => Set.Subset.rfl, (h a ha').1⟩,
          fun pp' hpp => ⟨Q, Sp, _, hins _ _ a hD, hQ, hSp, (h a ha').2 pp' hpp⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun Va pq hpq p' hp' =>
          ⟨Q, Sp, _, hun _ _ _ (hun _ _ _ hD), hQ, hSp, h Va pq hpq p' hp'⟩⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, Q, Sp, _, hD, hQ, hSp, h⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' =>
          ⟨Q, Sp, _, hins _ _ ℓ hD, hQ, hSp, h ℓ (fun h' => hl (hDD h')) p' hp'⟩⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, fun Vl pR hpR p₁ p' h1 h2 =>
          ⟨Q, Sp, _, hun _ _ _ (hun _ _ _ hD), hQ, hSp, h Vl pR hpR p₁ p' h1 h2⟩⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' =>
          ⟨Q, Sp, _, hD, hQ, hSp, h p' hp'⟩⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' =>
          ⟨Q, Sp, _, hun _ _ _ (hun _ _ _ hD), hQ, hSp, h Vl pR hpR p' hp'⟩⟩ }

end Weaken

end RAV

end SSA
