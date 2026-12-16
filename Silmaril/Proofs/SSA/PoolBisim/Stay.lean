module

public import Silmaril.Proofs.SSA.PoolBisim.Pair

/-!
# Matching runs that never take the focused thread’s next thread action

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}
  {t : 𝔸} {p : Part 𝔸 W Fml} {c d : Tree (thrSigF 𝔸 Fml S).R X}
  {s : (side M sem E F K t).Q} {x y z : RPos S E}

theorem Pairing.fits (h : Pairing M sem E F K t p c d s x y) :
    (side M sem E F K t).Fits p.1 s := by
  obtain ⟨_, _, _, _, _, _, _, he, _, hf⟩ := h.src
  change s = _ at he
  rw [he]
  exact hf

theorem Pairing.infs (h : Pairing M sem E F K t p c d s x y)
    (hi : (small M sem E F K t).Inf x) : RWins M sem E F K y := by
  have hk := h.src.known h.law h.id
  have hi' := (project h.law).inf h.src hi
  have hi'' := h.half.infs _ K s subset_rfl hk.env hk.state h.fits hi'
  exact small_inf h.law ((embed h.law).inf h.dst hi'')

/-- Agreement without an exit retains the environment and every passive
    thread. A divergence of the active thread can be retained as well. -/
private theorem Pairing.stay (h : Pairing M sem E F K t p c d s x y)
    (hr : (small M sem E F K t).Reach x z) :
    z.2.1.pool.dom ≠ ∅ ∧ ∃ w, (small M sem E F K t).Reach y w ∧ w.2.2.1 = z.2.2.1 ∧
      (∀ i, i ≠ t → w.2.1.pool.val i = z.2.1.pool.val i) ∧
      ((small M sem E F K t).Div z → (small M sem E F K t).Div w) := by
  have hk := h.src.known h.law h.id
  obtain ⟨⟨D, b, a, r⟩, hreach, hfocus⟩ := (project h.law).reach h.src hr
  let U := M.asys (X := Tree.End 𝔸 Fml S X) (side M sem E F K t)
  obtain ⟨D', b', a', hreach', hdiv⟩ : ∃ D' b' a',
      U.Reach (K, Tree.cut d, p.1, s) (D', b', a', r) ∧
      ((small M sem E F K t).Div z → U.Div (D', b', a', r)) := by
    by_cases hd : (small M sem E F K t).Div z
    · obtain ⟨D', b', a', hr', hd'⟩ := h.half.divAt _ K s subset_rfl hk.env hk.state h.fits r
        ⟨D, b, a, hreach, (project h.law).div hfocus hd⟩
      exact ⟨D', b', a', hr', fun _ => hd'⟩
    · obtain ⟨D', b', a', hr'⟩ := h.half.covers _ K s subset_rfl hk.env hk.state h.fits r
        ⟨D, b, a, hreach⟩
      exact ⟨D', b', a', hr', fun hd' => (hd hd').elim⟩
  obtain ⟨w, hw, hback⟩ := (embed h.law).reach h.dst hreach'
  obtain ⟨_, _, _, k, _, ht, _, he, _⟩ := hfocus
  have ⟨_, _, _, k', _, _, _, he', _⟩ := hback.1
  have hdsk := he'.symm.trans he
  refine ⟨?_, w, hw, congrArg Desk.state hdsk, ?_, fun hd => (embed h.law).div hback (hdiv hd)⟩
  · exact Finset.nonempty_iff_ne_empty.mp ⟨t, FMap.mem_dom_of_eq_some ht⟩
  · intro i hi
    have hval := congrArg (fun v => v.pool.pool.val i) hdsk
    simpa only [Cfg.hole, Cfg.setThr, FMap.val_insert_of_ne _ hi] using hval

theorem Pairing.cover (h : Pairing M sem E F K t p c d s x y)
    (hr : (small M sem E F K t).Reach x z) :
    z.2.1.pool.dom ≠ ∅ ∧ ∃ w, (small M sem E F K t).Reach y w ∧ w.2.2.1 = z.2.2.1 := by
  obtain ⟨hne, w, hw, hq, _⟩ := h.stay hr
  exact ⟨hne, w, hw, hq⟩

theorem Pairing.div (h : Pairing M sem E F K t p c d s x y)
    (hr : (small M sem E F K t).Reach x z) (hf : F z.2.2.1)
    (hd : (small M sem E F K t).Div z ∨ (window M sem E F K t).bot₂ z) : RWins M sem E F K y := by
  obtain ⟨_, w, hw, hq, hp, hdiv⟩ := h.stay hr
  refine Or.inr ⟨w, small_reach hw, hq.symm ▸ hf, ?_⟩
  rcases hd with hd | ⟨i, pi, hi, hb⟩
  · exact small_div (hdiv hd)
  · exact Sys.Div.of_bot ⟨i, pi, (hp i hi).trans hb⟩

end SSA.PoolBisim.Proofs
