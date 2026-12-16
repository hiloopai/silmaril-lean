module

public import Silmaril.Proofs.SSA.ThreadLaws.Replay

/-! A fork or local transition that can happen independently of the other threads. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

local notation "U" => sys M sem E
local notation "V" => paused M sem E t

variable (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
  {C : Finset 𝔸} {e : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {f : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- Keep the choice of result and the action on the active part, independently of the frame. -/
inductive Plan (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (t : 𝔸) :
    Thread → Resource → Finset 𝔸 → (Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X) → Prop
  | fork {P Q : Fml} {c : Thread} {r : 𝔸 → Thread} {p pc pp p' : Resource} {a : 𝔸} :
      Precise sem P → pc ∈ sem P → Join pc pp p → Join pp (hdl W a Q) p' →
      Plan M sem t (spawn P Q c r) p {a} (fun σ => park σ t a Q c (r a) pc p')
  | act {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Thread} {p : Resource}
      {C : Finset 𝔸} {b : S.Ret k} {h' : W} :
      M.LocalAct ⟨k, v⟩ → M.ActStep ⟨k, v⟩ p.1 C b h' →
      Plan M sem t (base k v κ) p C (fun σ => σ.setThr t (κ b) (h', p.2))

def advance (C : Finset 𝔸) (f : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X) (u : State) : State :=
  (u.1 ∪ C, f u.2.1, u.2.2)

structure Waiting (M : Machine 𝔸 S W) (sem : Fml → Set Resource)
    (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (e : Thread) (p : Resource)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  known : Known E u.1 u.2.1 u.2.2
  good : Good M sem u.1 u.2.1 (E.part u.2.2)
  val : u.2.1.pool.val t = some (e, p)

local notation "Wait" => Waiting M sem E t e p

theorem Waiting.id (h : Wait u) : t ∈ u.1 := (Cfg.supports_thr h.known.pool h.val).1

include hW in
theorem Waiting.tr (h : Wait u) (hs : (V).tr u v) : Wait v ∧ u.1 ⊆ v.1 := by
  rcases hs with ⟨s, hne, hs⟩ | ⟨b, hm⟩
  · have hx := hs.step
    exact ⟨⟨Known.step hW h.known hx, EStep.good hx h.good, (hs.other hne h.id).trans h.val⟩,
      by cases hs; exact Finset.subset_union_left.trans Finset.subset_union_left⟩
  · refine ⟨⟨Known.move (M := M) h.known hm, EMove.good hm h.good, ?_⟩, ?_⟩
    · cases hm with
      | mk _ _ he _ _ => exact he.ids.1 ▸ h.val
    · cases hm; exact Finset.subset_union_left.trans Finset.subset_union_left

include hW in
theorem Waiting.reach (h : Wait u) (hr : (V).Reach u v) : Wait v ∧ u.1 ⊆ v.1 := by
  induction hr with
  | refl => exact ⟨h, subset_rfl⟩
  | tail _ hs ih =>
    obtain ⟨hv, hd⟩ := ih.1.tr hW hs
    exact ⟨hv, ih.2.trans hd⟩

theorem Ahead.by {v : State} (h : Ahead M sem E t a (D, σ, q) v)
    (hf : Fits sem σ (E.part q)) : By M sem E t (D, σ, q) v := by
  cases h with
  | mk hk ha ht hP hc hj hh =>
    obtain ⟨z, hz⟩ := hf
    have hw := hk.supp_whole hz
    have hd : Disjoint {a} (D ∪ supp z.1) := by simpa [Finset.union_eq_left.mpr hw] using ha
    have he : D ∪ {a} ∪ supp z.1 = insert a D := by
      rw [Finset.union_right_comm, Finset.union_eq_left.mpr hw, Finset.union_singleton]
    rw [← he]
    exact By.mk hz (park_step hk hz ha ht hP hc hj hh) hd

include hW hI in
theorem Plan.by (hf : Plan M sem t e p C f) (h : Wait u) (hd : Disjoint C u.1) :
    By M sem E t u (advance C f u) := by
  obtain ⟨D, σ, q⟩ := u
  cases hf with
  | act hl hs => exact base_step hW hI h.known h.good.fits h.val hl hs hd
  | fork hp hc hj hh =>
    have hx := Ahead.mk (M := M) h.known (Finset.disjoint_singleton_left.mp hd) h.val hp hc hj hh
    simpa only [advance, Finset.union_singleton] using hx.by h.good.fits

private theorem Ahead.eq {u v w : State} (h : Ahead M sem E t a u v)
    (h' : Ahead M sem E t a u w) (hf : Fits sem u.2.1 (E.part u.2.2)) : v = w := by
  cases h' with
  | mk hk ha ht hp hc hj hh =>
    obtain ⟨_, hf⟩ := hf
    exact h.unique (park_step hk hf ha ht hp hc hj hh)

include hW hI hP in
theorem Plan.other (hf : Plan M sem t e p C f) (h : Wait u) (hs : (V).step u v)
    (hd : Disjoint C v.1) : (U).step (advance C f u) (advance C f v) := by
  obtain ⟨h', hD⟩ := h.tr hW (.inl hs)
  have hd' := hd.mono_right hD
  have hi := (hf.by hW hI h hd').step
  have hi' := (hf.by hW hI h' hd).step
  obtain ⟨s, hne, hs⟩ := hs
  obtain ⟨D, σ, q⟩ := u
  cases hf with
  | act hl he =>
    exact (hs.replay hW hI hP hne (FMap.mem_dom_of_eq_some h.val) h.known h.good
      (Known.step hW h.known hi) (EStep.good hi h.good).fits (EStep.good hi' h'.good).fits hd).step
  | fork hp hc hj hh =>
    cases hs with
    | mk hz hs hdis =>
      have h₁ := Ahead.mk (M := M) h.known (Finset.disjoint_singleton_left.mp hd') h.val hp hc hj hh
      have h₂ := Ahead.mk (M := M) h'.known (Finset.disjoint_singleton_left.mp hd) h'.val hp hc hj hh
      obtain ⟨_, hx, he⟩ := h₁.other hW hz hs hdis hne (Finset.disjoint_singleton_left.mp hd)
      rw [he.eq h₂ h'.good.fits] at hx
      simpa only [advance, Finset.union_singleton] using hx

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem move_set {g g' : Resource} {l : MvLbl 𝔸 W Fml X}
    (hm : Move sem σ g l τ g') (ht : t ∈ σ.pool.dom) :
    Move sem (σ.setThr t e p) g l (τ.setThr t e p) g' := by
  cases hm with
  | quiet hx => exact .quiet hx
  | cont hx hj hj' => exact Move.cont (σ := σ.setThr t e p) hx hj hj'
  | node he hd =>
    exact .node he (by simpa [Cfg.setThr, Finset.insert_eq_of_mem ht] using hd)

include hW hI in
theorem Plan.move (hf : Plan M sem t e p C f) (h : Wait u) {b : Bool} (hm : (V).move u b v)
    (hd : Disjoint C v.1) : (U).move (advance C f u) b (advance C f v) := by
  obtain ⟨h', hD⟩ := h.tr hW (.inr ⟨b, hm⟩)
  have hd' := hd.mono_right hD
  have hi := (hf.by hW hI h hd').step
  have hi' := (hf.by hW hI h' hd).step
  cases hm with
  | @mk D σ τ q q' B N l z hz he hm hf₁ hb =>
    cases hf with
    | fork hp hc hj hh =>
      have h₁ := Ahead.mk (M := M) h.known (Finset.disjoint_singleton_left.mp hd') h.val hp hc hj hh
      have h₂ := Ahead.mk (M := M) h'.known (Finset.disjoint_singleton_left.mp hd) h'.val hp hc hj hh
      obtain ⟨_, hx, hy⟩ := h₁.move (acc := b) (EMove.mk hz he hm hf₁ hb) (Finset.disjoint_singleton_left.mp hd)
      rw [hy.eq h₂ h'.good.fits] at hx
      simpa only [advance, Finset.union_singleton] using hx
    | act hl ha =>
      obtain ⟨z', hf'⟩ := (EStep.good hi h.good).fits
      have hw' : supp z'.1 ⊆ D ∪ C := (Known.step hW h.known hi).supp_whole hf'
      have hw : supp z.1 ⊆ D := h.known.supp_whole hz
      have hB := h.known.env.known _ _ _ _ _ _ he
      have hd₂ : Disjoint B (D ∪ C) := Finset.disjoint_union_right.mpr
        ⟨hb.mono_right Finset.subset_union_left, hd.symm.mono_left
          ((hB.trans Finset.subset_union_right).trans Finset.subset_union_left)⟩
      have heq : D ∪ N ∪ supp z.1 ∪ C = D ∪ C ∪ N ∪ supp z'.1 := by
        rw [Finset.union_eq_left.mpr (hw.trans Finset.subset_union_left),
          Finset.union_eq_left.mpr (hw'.trans Finset.subset_union_left), Finset.union_right_comm]
      simp only [advance]
      rw [heq]
      exact EMove.mk hf' he (move_set hm (FMap.mem_dom_of_eq_some h.val)) (EStep.good hi' h'.good).fits
        (hd₂.mono_right (Finset.union_subset subset_rfl hw'))

end SSA.Pool.ThreadLaws
