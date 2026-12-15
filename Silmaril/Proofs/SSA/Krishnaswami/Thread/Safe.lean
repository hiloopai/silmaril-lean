module

public import Silmaril.SSA.Krishnaswami.Thread.Safe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Safe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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

section Basic

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml}
  {D D' : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem SafeTF.proof_mono {R R' : SafeRel 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p m O, R Q Sp D c p m O → R' Q Sp D c p m O)
    (hF : M.SafeTF tot sem lvl R Q Sp D c p m O) : M.SafeTF tot sem lvl R' Q Sp D c p m O where
  sup := hF.sup
  bot := hF.bot
  ret := hF.ret
  stop := hF.stop
  base k v κ e g w hj := by
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    exact ⟨h', hj', hR _ _ _ _ _ _ _ hr⟩
  fork κ e := by
    obtain ⟨Qf, pc, pp, hQ, hj, hn, h⟩ := hF.fork κ e
    exact ⟨Qf, pc, pp, hQ, hj, hn, fun a ha =>
      ⟨hR _ _ _ _ _ _ _ (h a ha).1, fun pp' hpp => hR _ _ _ _ _ _ _ ((h a ha).2 pp' hpp)⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' => hR _ _ _ _ _ _ _ (h pq hpq p' hp')⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, hR _ _ _ _ _ _ _ h⟩
  newlock κ e := by
    obtain ⟨Rf, pR, p₀, hR', hm, hj, hn, h⟩ := hF.newlock κ e
    exact ⟨Rf, pR, p₀, hR', hm, hj, hn, fun ℓ hl p' hp' => hR _ _ _ _ _ _ _ (h ℓ hl p' hp')⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 => hR _ _ _ _ _ _ _ (h pR hpR p₁ p' h1 h2)⟩
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, fun p' hp' => hR _ _ _ _ _ _ _ (h p' hp')⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => hR _ _ _ _ _ _ _ (h pR hpR p' hp')⟩

theorem SafeTF.proof_monoD {R : SafeRel 𝔸 S W Fml X} (hQ : MonoD Q) (hSp : MonoD Sp)
    (hF : M.SafeTF tot sem lvl R Q Sp D c p m O) (hD : D ⊆ D') :
    M.SafeTF tot sem lvl
      (fun Q Sp D' c p m O => MonoD Q ∧ MonoD Sp ∧ ∃ D, D ⊆ D' ∧ R Q Sp D c p m O)
      Q Sp D' c p m O where
  sup := supports_mono hD hF.sup
  bot := hF.bot
  ret x e := hQ O hD (hF.ret x e)
  stop κ e := hSp O hD (hF.stop κ e)
  base k v κ e g w hj := by
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs (hd.mono_right hD)
    exact ⟨h', hj', hQ, hSp, _,
      Finset.union_subset_union_left (Finset.union_subset_union_left hD), hr⟩
  fork κ e := by
    obtain ⟨Qf, pc, pp, hQf, hj, hn, h⟩ := hF.fork κ e
    refine ⟨Qf, pc, pp, hQf.trans hD, hj, hn, fun a ha => ?_⟩
    have ha' : a ∉ D := fun h => ha (hD h)
    exact ⟨⟨fun _ => monotone_const, monoD_stopPost tot sem Qf, _,
        Finset.insert_subset_insert a hD, (h a ha').1⟩,
      fun pp' hpp => ⟨hQ, hSp, _, Finset.insert_subset_insert a hD, (h a ha').2 pp' hpp⟩⟩
  join a κ e := by
    obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
    exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' =>
      ⟨hQ, hSp, _, Finset.union_subset_union_left hD, h pq hpq p' hp'⟩⟩
  detach a κ e := by
    obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
    exact ⟨Qf, p₀, hj, he, hQ, hSp, _, hD, h⟩
  newlock κ e := by
    obtain ⟨Rf, pR, p₀, hRf, hm, hj, hn, h⟩ := hF.newlock κ e
    exact ⟨Rf, pR, p₀, hRf.trans hD, hm, hj, hn, fun ℓ hl p' hp' =>
      ⟨hQ, hSp, _, Finset.insert_subset_insert ℓ hD, h ℓ (fun h => hl (hD h)) p' hp'⟩⟩
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
    exact ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
      ⟨hQ, hSp, _, Finset.union_subset_union_left hD, h pR hpR p₁ p' h1 h2⟩⟩
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
    exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, fun p' hp' => ⟨hQ, hSp, _, hD, h p' hp'⟩⟩
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
    exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
      ⟨hQ, hSp, _, Finset.union_subset_union_left hD, h pR hpR p' hp'⟩⟩

theorem proof_safeTF_ret {R : SafeRel 𝔸 S W Fml X} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X)) (hm : (x, p) ∈ Q O D) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.ret x) p m O where
  sup := hx
  bot e := (Tree.bot_ne_ret x e.symm).elim
  ret _ e := Tree.ret_inj e ▸ hm
  stop κ e := (Tree.ret_ne_node _ _ κ e).elim
  base _ _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  fork κ e := (Tree.ret_ne_node _ _ κ e).elim
  join _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  detach _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  newlock κ e := (Tree.ret_ne_node _ _ κ e).elim
  acquire _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  release _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  destroy _ κ e := (Tree.ret_ne_node _ _ κ e).elim

theorem proof_safeTF_bot {R : SafeRel 𝔸 S W Fml X} (ht : ¬ tot) :
    M.SafeTF tot sem lvl R Q Sp D (⊥ : Tree (thrSig 𝔸 S).R X) p m O where
  sup π _ := Tree.smul_bot π
  bot _ := ht
  ret x e := (Tree.bot_ne_ret x e).elim
  stop κ e := (Tree.bot_ne_node _ κ e).elim
  base _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  fork κ e := (Tree.bot_ne_node _ κ e).elim
  join _ κ e := (Tree.bot_ne_node _ κ e).elim
  detach _ κ e := (Tree.bot_ne_node _ κ e).elim
  newlock κ e := (Tree.bot_ne_node _ κ e).elim
  acquire _ κ e := (Tree.bot_ne_node _ κ e).elim
  release _ κ e := (Tree.bot_ne_node _ κ e).elim
  destroy _ κ e := (Tree.bot_ne_node _ κ e).elim

theorem SafeT.proof_unfold (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeTF tot sem lvl (M.SafeT tot sem lvl) Q Sp D c p m O := by
  obtain ⟨R, hR, hstep⟩ := hs
  exact (hstep Q Sp D c p m O hR).proof_mono fun Q Sp D c p m O hr => ⟨R, hr, hstep⟩

theorem SafeT.proof_mono (hQ : MonoD Q) (hSp : MonoD Sp) (hs : M.SafeT tot sem lvl Q Sp D c p m O)
    (hD : D ⊆ D') : M.SafeT tot sem lvl Q Sp D' c p m O := by
  refine ⟨fun Q Sp D' c p m O =>
    MonoD Q ∧ MonoD Sp ∧ ∃ D, D ⊆ D' ∧ M.SafeT tot sem lvl Q Sp D c p m O, ⟨hQ, hSp, D, hD, hs⟩, ?_⟩
  rintro Q Sp D' c p m O ⟨hQ, hSp, D, hD, hs⟩
  exact hs.proof_unfold.proof_monoD hQ hSp hD

theorem proof_safeTO_iff {α : Ordinal.{u}} : M.SafeTO tot sem lvl α Q Sp D c p m O ↔
    ∃ β, β < α ∧ M.SafeTF tot sem lvl (M.SafeTO tot sem lvl β) Q Sp D c p m O := by
  rw [SafeTO]
  simp only [exists_prop]

theorem SafeTO.proof_mono_rank {α α' : Ordinal.{u}} (h : α ≤ α')
    (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) : M.SafeTO tot sem lvl α' Q Sp D c p m O := by
  obtain ⟨β, hβ, hF⟩ := proof_safeTO_iff.1 hs
  exact proof_safeTO_iff.2 ⟨β, hβ.trans_le h, hF⟩

theorem SafeTO.proof_mono {α : Ordinal.{u}} (hQ : MonoD Q) (hSp : MonoD Sp)
    (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) (hD : D ⊆ D') :
    M.SafeTO tot sem lvl α Q Sp D' c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D D' c p m O with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := proof_safeTO_iff.1 hs
    exact proof_safeTO_iff.2 ⟨β, hβ, (hF.proof_monoD hQ hSp hD).proof_mono
      fun _ _ _ _ _ _ _ ⟨hQ, hSp, _, hD, h⟩ => ih β hβ hQ hSp h hD⟩

theorem SafeTot.proof_fold (h : M.SafeTF tot sem lvl (M.SafeTot tot sem lvl) Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q Sp D c p m O := by
  let rk : PostT 𝔸 W Fml X × PostP 𝔸 W Fml × Finset 𝔸 × Tree (thrSig 𝔸 S).R X × Part 𝔸 W Fml ×
      WithTop ℕ × Finset ℕ → Ordinal.{u} := fun y =>
    sInf {α | M.SafeTO tot sem lvl α y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2}
  refine ⟨Order.succ (⨆ y, rk y), proof_safeTO_iff.2 ⟨_, Order.lt_succ _, h.proof_mono ?_⟩⟩
  rintro Q Sp D c p m O ⟨α, hα⟩
  have h1 : M.SafeTO tot sem lvl (rk (Q, Sp, D, c, p, m, O)) Q Sp D c p m O :=
    csInf_mem (s := {α | M.SafeTO tot sem lvl α Q Sp D c p m O}) ⟨α, hα⟩
  exact h1.proof_mono_rank (Ordinal.le_iSup rk _)

theorem SafeTot.proof_induction {P : SafeRel 𝔸 S W Fml X}
    (hP : ∀ Q Sp D c p m O, M.SafeTF tot sem lvl
      (fun Q Sp D c p m O => M.SafeTot tot sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O)
      Q Sp D c p m O → P Q Sp D c p m O)
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) : P Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := hs
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨β, hβ, hF⟩ := proof_safeTO_iff.1 hα
    exact hP _ _ _ _ _ _ _ (hF.proof_mono fun _ _ _ _ _ _ _ h => ⟨⟨β, h⟩, ih β hβ h⟩)

end Basic

end Machine

end SSA
