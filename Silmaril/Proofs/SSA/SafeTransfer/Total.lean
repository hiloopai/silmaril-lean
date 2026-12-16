module

public import Silmaril.SSA.SafeTransfer.Defs

/-!
The forward proof extends Neel Krishnaswami's `Safe.safeDTot_op` in
`lean/SSA/Thread/SafeDTotLaws.lean`. Cancellation recovers every framed
successor in the converse, including when the environment changes frames.
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

variable {D : Finset 𝔸} {c : Tree S.R X} {h : W} {Q : Finset 𝔸 → Set (X × W)}
  {x : FramedConfig 𝔸 S W X}

theorem SafeTransfer.progress_iff :
    M.FramedProgress tot x ↔ Acc M.FramedNext x ∧
      ∀ y, Relation.ReflTransGen M.FramedNext y x → tot → M.FramedLive y := by
  constructor
  · intro h
    induction h with
    | intro live next ih =>
      refine ⟨.intro _ (fun y hy => (ih y hy).1), ?_⟩
      intro y hy
      cases hy with
      | refl => exact live
      | tail hz hz' => exact (ih _ hz').2 y hz
  · rintro ⟨ha, hl⟩
    induction ha with
    | intro x _ ih =>
      exact .intro (hl x .refl) fun y hy => ih y hy fun z hz => hl z (hz.tail hy)

theorem SafeTransfer.toDetermined (hp : M.FramedProgress tot x)
    (hs : M.Safe {emp} x.1 x.2.1 x.2.2 Q)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeDTot tot sem lvl (framedPost Q τ O) Sp x.1 (Tree.thrF x.2.1) (x.2.2, τ) m O := by
  induction hp with
  | @intro x live _ ih =>
    obtain ⟨D, c, h⟩ := x
    change M.Safe {emp} D c h Q at hs
    change M.SafeDTot tot sem lvl _ _ D (Tree.thrF c) (h, τ) m O
    have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) hs.supports
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
    · rw [Tree.thrF_bot]
      exact SafeDTot.fold (safeDTF_bot fun ht => (live ht).1 rfl)
    · rw [Tree.thrF_ret] at hsup ⊢
      exact safeDTot_ret hsup ⟨rfl, rfl, hs.ret_mem⟩
    · rw [Tree.thrF_node_mk] at hsup ⊢
      refine safeDTot_base hsup fun g w hj => ?_
      obtain ⟨hnf, hst⟩ := hs.unfold.2.2 emp h g w rfl (join_emp h) hj
      refine ⟨hnf _ κ rfl, fun ht => (live ht).2 _ κ rfl g w hj, fun B b w' hstep hd => ?_⟩
      obtain ⟨Os, hO, hmem, hsub, hdis⟩ := hstep
      have st : M.StepN (Tree.node (⟨k, v⟩ : S.Act) κ) w B (supp (b, w')) (κ b) w' :=
        ⟨⟨k, v⟩, κ, Os, b, rfl, hO, hmem, hsub, ⟨D, hs.supports, hd⟩, hdis, rfl, rfl⟩
      obtain ⟨h', s', hs', hI, hj', hg', hr⟩ := hst _ _ _ _ st hd
      obtain rfl : s' = emp := hI
      obtain rfl := join_func (join_emp h') hj'
      exact ⟨h', hg', ih (D ∪ supp w ∪ supp (b, w'), κ b, h')
        ⟨g, w, B, _, w', hj, st, hd, hg', rfl⟩ hr⟩

theorem SafeTransfer.ofChosen {Qt : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot tot sem lvl Qt Sp D (Tree.thr c) p m O) :
    M.FramedProgress tot (D, c, p.1) := by
  refine SafeTot.induction (P := fun _ _ D t p _ _ =>
    ∀ c : Tree S.R X, t = Tree.thr c → M.FramedProgress tot (D, c, p.1)) ?_ hs c rfl
  rintro Qt Sp D _ p m O hF c rfl
  refine .intro (fun ht => ⟨?_, ?_⟩) ?_
  · intro e
    change c = ⊥ at e
    exact hF.bot (by rw [e, Tree.thr_bot]) ht
  · rintro ⟨k, v⟩ κ e g w hj
    change c = Tree.node _ κ at e
    exact (hF.base k v _ (by rw [e, Tree.thr_node_mk]) g w hj).2.1 ht
  · rintro ⟨E, t, h⟩ ⟨g, w, B, N, w', hj, st, hd, hg, eE⟩
    change E = D ∪ supp w ∪ N at eE
    change M.StepN c w B N t w' at st
    obtain ⟨⟨k, v⟩, κ, Os, b, rfl, hO, hm, hb, _, hw, rfl, rfl⟩ := st
    obtain ⟨h', hg', _, ih⟩ := (hF.base k v _ (Tree.thr_node_mk k v κ) g w hj).2.2
      B b w' ⟨Os, hO, hm, hb, hw⟩ hd
    have eh : h = h' := join_cancel hg hg'
    subst E h
    exact ih _ rfl

end SSA.Machine
