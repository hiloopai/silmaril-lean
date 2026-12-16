module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) (tot : Prop) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) (lvl : Fml → ℕ) {X : Type} [Nominal 𝔸 X]

variable {MR tot semR lvl}

variable {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem RSafeDTF.proof_mono {R R' : RSafeRelT 𝔸 S Mem Fml X}
    (hR : ∀ Q Sp D V c p m O, R Q Sp D V c p m O → R' Q Sp D V c p m O)
    (hF : RSafeDTF MR tot semR lvl R Q Sp D V c p m O) :
    RSafeDTF MR tot semR lvl R' Q Sp D V c p m O where
  sup := hF.sup
  view := hF.view
  bot := hF.bot
  ret := hF.ret
  stop := hF.stop
  base k v κ e g w hj := by
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
    refine ⟨hnf, hne, fun B b V' w' hs hd => ?_⟩
    obtain ⟨p', hj', hr⟩ := hst B b V' w' hs hd
    exact ⟨p', hj', hR _ _ _ _ _ _ _ _ hr⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
    exact ⟨hP, pc, pp, hpc, hj, hn, fun a ha =>
      ⟨hR _ _ _ _ _ _ _ _ (h a ha).1, fun pp' hpp => hR _ _ _ _ _ _ _ _ ((h a ha).2 pp' hpp)⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, hb, fun Va pq hpq p' hp' => hR _ _ _ _ _ _ _ _ (h Va pq hpq p' hp')⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, hR _ _ _ _ _ _ _ _ h⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' => hR _ _ _ _ _ _ _ _ (h ℓ hl p' hp')⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, hb, fun Vl pR hpR p₁ p' h1 h2 =>
      hR _ _ _ _ _ _ _ _ (h Vl pR hpR p₁ p' h1 h2)⟩
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' =>
      hR _ _ _ _ _ _ _ _ (h p' hp')⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun Vl pR hpR p' hp' => hR _ _ _ _ _ _ _ _ (h Vl pR hpR p' hp')⟩

theorem proof_rSafeDTF_ret {R : RSafeRelT 𝔸 S Mem Fml X} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ Q O D) :
    RSafeDTF MR tot semR lvl R Q Sp D V (Tree.ret x) p m O where
  sup := hx
  view := hV
  bot e := (Tree.bot_ne_ret x e.symm).elim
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

theorem proof_rSafeDTO_iff {α : Ordinal.{0}} : RSafeDTO MR tot semR lvl α Q Sp D V c p m O ↔
    ∃ β, β < α ∧ RSafeDTF MR tot semR lvl (RSafeDTO MR tot semR lvl β) Q Sp D V c p m O := by
  rw [RSafeDTO]
  simp only [exists_prop]

theorem RSafeDTO.proof_mono_rank {α α' : Ordinal.{0}} (h : α ≤ α')
    (hs : RSafeDTO MR tot semR lvl α Q Sp D V c p m O) :
    RSafeDTO MR tot semR lvl α' Q Sp D V c p m O := by
  obtain ⟨β, hβ, hF⟩ := proof_rSafeDTO_iff.1 hs
  exact proof_rSafeDTO_iff.2 ⟨β, hβ.trans_le h, hF⟩

theorem RSafeDTot.proof_fold (h : RSafeDTF MR tot semR lvl (RSafeDTot MR tot semR lvl) Q Sp D V c p m O) :
    RSafeDTot MR tot semR lvl Q Sp D V c p m O := by
  let rk : RPostQT 𝔸 Mem Fml X × RPostST 𝔸 Mem Fml × Finset 𝔸 × RA.View 𝔸 ×
      Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 Mem Fml × WithTop ℕ × Finset ℕ → Ordinal.{0} := fun y =>
    sInf {α | RSafeDTO MR tot semR lvl α y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2}
  refine ⟨Order.succ (⨆ y, rk y), proof_rSafeDTO_iff.2 ⟨_, Order.lt_succ _, h.proof_mono ?_⟩⟩
  rintro Q Sp D V c p m O ⟨α, hα⟩
  have h1 : RSafeDTO MR tot semR lvl (rk (Q, Sp, D, V, c, p, m, O)) Q Sp D V c p m O :=
    csInf_mem (s := {α | RSafeDTO MR tot semR lvl α Q Sp D V c p m O}) ⟨α, hα⟩
  exact h1.proof_mono_rank (Ordinal.le_iSup rk _)

theorem RSafeDTot.proof_induction {P : RSafeRelT 𝔸 S Mem Fml X}
    (hP : ∀ Q Sp D V c p m O, RSafeDTF MR tot semR lvl
      (fun Q Sp D V c p m O => RSafeDTot MR tot semR lvl Q Sp D V c p m O ∧ P Q Sp D V c p m O)
      Q Sp D V c p m O → P Q Sp D V c p m O)
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) : P Q Sp D V c p m O := by
  obtain ⟨α, hα⟩ := hs
  induction α using WellFoundedLT.induction generalizing Q Sp D V c p m O with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := proof_rSafeDTO_iff.1 hα
    exact hP _ _ _ _ _ _ _ _ (hF.proof_mono fun _ _ _ _ _ _ _ _ h => ⟨⟨β, h⟩, ih β hβ h⟩)

end RAV

end SSA
