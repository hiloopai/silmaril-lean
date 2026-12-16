module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PartsTot.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) (tot : Prop) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  (lvl : Fml → ℕ) {X : Type u} [Nominal 𝔸 X]

variable {M tot sem lvl}

variable {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem SafeDTFRev.proof_mono {R R' : SafeRelDT 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p m O, R Q Sp D c p m O → R' Q Sp D c p m O)
    (hF : M.SafeDTFRev tot sem lvl R Q Sp D c p m O) : M.SafeDTFRev tot sem lvl R' Q Sp D c p m O where
  sup := hF.sup
  bot := hF.bot
  ret := hF.ret
  stop := hF.stop
  base k v κ e g w hj := by
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    exact ⟨h', hj', hR _ _ _ _ _ _ _ hr⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
    exact ⟨hP, pc, pp, hpc, hj, hn, fun a ha =>
      ⟨hR _ _ _ _ _ _ _ (h a ha).1, fun pp' hpp => hR _ _ _ _ _ _ _ ((h a ha).2 pp' hpp)⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' => hR _ _ _ _ _ _ _ (h pq hpq p' hp')⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, hR _ _ _ _ _ _ _ h⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
    exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' => hR _ _ _ _ _ _ _ (h ℓ hl p' hp')⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 => hR _ _ _ _ _ _ _ (h pR hpR p₁ p' h1 h2)⟩
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' => hR _ _ _ _ _ _ _ (h p' hp')⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => hR _ _ _ _ _ _ _ (h pR hpR p' hp')⟩

theorem proof_safeDTF_retRev {R : SafeRelDT 𝔸 S W Fml X} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ Q O D) : M.SafeDTFRev tot sem lvl R Q Sp D (Tree.ret x) p m O where
  sup := hx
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

theorem proof_safeDTF_botRev {R : SafeRelDT 𝔸 S W Fml X} (ht : ¬ tot) :
    M.SafeDTFRev tot sem lvl R Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p m O where
  sup π _ := Tree.smul_bot π
  bot _ := ht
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

theorem proof_safeDTO_iffRev {α : Ordinal.{u}} : M.SafeDTORev tot sem lvl α Q Sp D c p m O ↔
    ∃ β, β < α ∧ M.SafeDTFRev tot sem lvl (M.SafeDTORev tot sem lvl β) Q Sp D c p m O := by
  rw [SafeDTORev]
  simp only [exists_prop]

theorem SafeDTORev.proof_mono_rank {α α' : Ordinal.{u}} (h : α ≤ α')
    (hs : M.SafeDTORev tot sem lvl α Q Sp D c p m O) : M.SafeDTORev tot sem lvl α' Q Sp D c p m O := by
  obtain ⟨β, hβ, hF⟩ := proof_safeDTO_iffRev.1 hs
  exact proof_safeDTO_iffRev.2 ⟨β, hβ.trans_le h, hF⟩

theorem SafeDTotRev.proof_fold (h : M.SafeDTFRev tot sem lvl (M.SafeDTotRev tot sem lvl) Q Sp D c p m O) :
    M.SafeDTotRev tot sem lvl Q Sp D c p m O := by
  let rk : PostT 𝔸 W Fml X × PostP 𝔸 W Fml × Finset 𝔸 × Tree (thrSigF 𝔸 Fml S).R X ×
      Part 𝔸 W Fml × WithTop ℕ × Finset ℕ → Ordinal.{u} := fun y =>
    sInf {α | M.SafeDTORev tot sem lvl α y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2}
  refine ⟨Order.succ (⨆ y, rk y), proof_safeDTO_iffRev.2 ⟨_, Order.lt_succ _, h.proof_mono ?_⟩⟩
  rintro Q Sp D c p m O ⟨α, hα⟩
  have h1 : M.SafeDTORev tot sem lvl (rk (Q, Sp, D, c, p, m, O)) Q Sp D c p m O :=
    csInf_mem (s := {α | M.SafeDTORev tot sem lvl α Q Sp D c p m O}) ⟨α, hα⟩
  exact h1.proof_mono_rank (Ordinal.le_iSup rk _)

theorem SafeDTotRev.proof_induction {P : SafeRelDT 𝔸 S W Fml X}
    (hP : ∀ Q Sp D c p m O, M.SafeDTFRev tot sem lvl
      (fun Q Sp D c p m O => M.SafeDTotRev tot sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O)
      Q Sp D c p m O → P Q Sp D c p m O)
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) : P Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := hs
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := proof_safeDTO_iffRev.1 hα
    exact hP _ _ _ _ _ _ _ (hF.proof_mono fun _ _ _ _ _ _ _ h => ⟨⟨β, h⟩, ih β hβ h⟩)

end Machine

end SSA
