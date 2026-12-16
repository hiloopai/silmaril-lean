module

public import Silmaril.Proofs.SSA.ThreadLaws.Anticipate
public import Silmaril.SSA.Krishnaswami.Thread.PartsTot.Thms

/-! Normalization of a local, totally safe segment on its own part of a thread. -/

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

variable {Y : Type} {B : Finset 𝔸} {k : S.Kind} {v : S.Arg k}
  (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
  (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

local notation "U" => sys M sem E
local notation "Segment" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) Y

/-- Every node is a local action of the model. -/
def localNode (M : Machine 𝔸 S W) : (thrSigF 𝔸 Fml S).Act → Prop
  | ⟨.inl k, v⟩ => M.LocalAct ⟨k, v⟩
  | ⟨.inr _, _⟩ => False

/-- The portion of total safety needed to normalize an initial segment. -/
inductive Total (M : Machine 𝔸 S W) : Finset 𝔸 → Segment → Resource → Prop
  | ret (D : Finset 𝔸) (x : Y) (p : Resource) : Total M D (Tree.ret x) p
  | act {D : Finset 𝔸} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Segment} {p : Resource} :
      M.LocalAct ⟨k, v⟩ → M.step ⟨k, v⟩ p.1 ≠ none → M.step ⟨k, v⟩ p.1 ≠ some ∅ →
      (∀ B b w', M.ActStep ⟨k, v⟩ p.1 B b w' → Disjoint B D →
        Total M (D ∪ supp p.1 ∪ supp (b, w')) (κ b) (w', p.2)) →
      Total M D (base k v κ) p

theorem total_of_safe [Nominal 𝔸 Y] {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {c : Segment} {p : Resource} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot True sem lvl Q Sp D c p m O) (hl : Machine.Acts (localNode M) c) :
    Total M D c p := by
  refine Machine.SafeDTot.induction (P := fun _ _ D c p _ _ => Machine.Acts (localNode M) c →
    Total M D c p) ?_ hs hl
  intro Q Sp D c p m O hf hc
  rcases Tree.cases c with hb | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact (hf.bot hb trivial).elim
  · exact .ret _ _ _
  · obtain ⟨hv, hκ⟩ := hc.node
    cases k with
    | inr _ => exact hv.elim
    | inl k =>
      obtain ⟨h0, hn, hh⟩ := hf.base k v κ rfl _ _ (join_emp _)
      refine .act hv h0 (hn trivial) ?_
      intro B b w' hs hd
      obtain ⟨w, hj, _, hw⟩ := hh _ _ _ hs hd
      obtain rfl := join_func hj (join_emp w)
      exact hw (hκ b)

/-- A finite sequence of unframed actions, retaining the union of its fresh names. -/
inductive Path (M : Machine 𝔸 S W) : Segment → Resource → Finset 𝔸 → Y → Resource → Prop
  | ret (x : Y) (p : Resource) : Path M (Tree.ret x) p ∅ x p
  | act {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Segment} {p p' : Resource}
      {B C : Finset 𝔸} {b : S.Ret k} {w' : W} {x : Y} :
      M.LocalAct ⟨k, v⟩ → M.ActStep ⟨k, v⟩ p.1 B b w' → Disjoint C B →
      Path M (κ b) (w', p.2) C x p' → Path M (base k v κ) p (B ∪ C) x p'

variable {b : S.Ret k} {h' : W} {y y' g p : Part 𝔸 W Fml}
  {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}

theorem Waiting.supp_fst (h : Waiting M sem E t (base k v κ) p (D, σ, q)) : supp p.1 ⊆ D := by
  have hp := (Cfg.supports_thr h.known.pool h.val).2.2
  rw [show supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 from supp_prod _ _] at hp
  exact Finset.subset_union_left.trans hp

include hW in
theorem act_frame (h : Waiting M sem E t (base k v κ) p (D, σ, q)) (hj : Join y g p)
    (hl : M.LocalAct ⟨k, v⟩) (hs : M.ActStep ⟨k, v⟩ y.1 B b h') (hd : Disjoint B D) :
    ∃ w', Join (h', y.2) g (w', p.2) ∧ M.ActStep ⟨k, v⟩ p.1 B b w' := by
  have h0 : M.step ⟨k, v⟩ y.1 ≠ none := by obtain ⟨_, he, _⟩ := hs; rw [he]; exact Option.some_ne_none _
  obtain ⟨w', hj', hs'⟩ := local_move hW hl h0 (join_emp _) hs (join_emp _) hj.1
    (hd.mono_right (arg_known h.known h.val)) (hd.mono_right h.supp_fst)
  exact ⟨w', ⟨hj', hj.2⟩, hs'⟩

include hW in
theorem act_unframe (h : Waiting M sem E t (base k v κ) p (D, σ, q)) (hj : Join y g p)
    (hl : M.LocalAct ⟨k, v⟩) (h0 : M.step ⟨k, v⟩ y.1 ≠ none)
    (hs : M.ActStep ⟨k, v⟩ p.1 B b h') (hd : Disjoint B D) :
    ∃ w', Join (w', y.2) g (h', p.2) ∧ M.ActStep ⟨k, v⟩ y.1 B b w' := by
  have ha := hd.mono_right (arg_known h.known h.val)
  obtain ⟨O, ho, hm, hb, hw⟩ := hs
  obtain ⟨w', hj'⟩ := hl.frame h0 hj.1 ho hm hb ha hw
  have hd' := hw.mono_right (show supp y.1 ⊆ supp p.1 by rw [hW _ _ _ hj.1]; exact Finset.subset_union_left)
  exact ⟨w', ⟨hj', hj.2⟩, pers_move hW hl.persAct h0 hj.1 ⟨O, ho, hm, hb, hw⟩ hj'
    (join_emp _) (join_emp _) ha hd'⟩

variable {d : Tree (thrSigF 𝔸 Fml S).R Y} {r : Y → Tree (thrSigF 𝔸 Fml S).R X}
  {x : Y} {o : Obs S E}

include hW hI in
theorem Path.run (hx : Path M d y B x y') (hj : Join y g p) (hd : Disjoint B D)
    (hw : Waiting M sem E t (Tree.bind d r) p (D, σ, q)) :
    ∃ p', Join y' g p' ∧ (U).SReach (D, σ, q) (D ∪ B, σ.setThr t (r x) p', q) := by
  induction hx generalizing σ D p with
  | ret =>
    rw [Tree.ret_bind] at hw
    refine ⟨p, hj, ?_⟩
    rw [Finset.union_empty, Cfg.setThr_self hw.val]
    exact .refl
  | @act k v κ y _ B C b w' _ hl hs hc _ ih =>
    erw [base, Tree.bind_node] at hw
    have hd₁ := hd.mono_left Finset.subset_union_left
    have hd₂ := Finset.disjoint_union_right.mpr ⟨hd.mono_left Finset.subset_union_right, hc⟩
    obtain ⟨h', hj', hs'⟩ := act_frame hW hw hj hl hs hd₁
    have hs₁ := (base_step hW hI hw.known hw.good.fits hw.val hl hs' hd₁).step
    obtain ⟨pf, hf, hr⟩ := ih hj' hd₂
      ⟨Known.step hW hw.known hs₁, EStep.good hs₁ hw.good, FMap.val_insert_self _ _ _⟩
    refine ⟨pf, hf, ?_⟩
    rw [Cfg.setThr_setThr, Finset.union_assoc] at hr
    exact hr.head hs₁

include hW hI hP hE hsem in
theorem Total.front {D₀ : Finset 𝔸} (ht : Total M D₀ d y)
    (hD : D₀ ⊆ D) (hj : Join y g p) (hw : Waiting M sem E t (Tree.bind d r) p (D, σ, q))
    (ho : o.seen U (D, σ, q)) :
    ∃ B x y' p', Path M d y B x y' ∧ Join y' g p' ∧ Disjoint B D ∧
      o.seen U (D ∪ B, σ.setThr t (r x) p', q) := by
  induction ht generalizing D σ p with
  | ret =>
    rw [Tree.ret_bind] at hw
    refine ⟨∅, _, _, p, .ret _ _, hj, Finset.disjoint_empty_left _, ?_⟩
    rwa [Finset.union_empty, Cfg.setThr_self hw.val]
  | @act D₀ k v κ y hl h0 hn _ ih =>
    erw [base, Tree.bind_node] at hw
    have hp := hl.safe h0 hj.1
    have hp' : M.step ⟨k, v⟩ p.1 ≠ some ∅ := by
      obtain ⟨B, b, h', hs, hd⟩ := act_exists h0 hn D
      obtain ⟨_, _, O, he, hm, _⟩ := act_frame hW hw hj hl hs hd
      intro he'
      rw [Option.some.inj (he.symm.trans he')] at hm
      exact hm
    obtain ⟨_, hs, ho'⟩ := front_base hW hI hP hE hsem hw ho hl hp'
    obtain ⟨B, b, h', hs', hd, rfl⟩ := base_inv hW hI hw.known hw.val hl.persAct hp hs
    obtain ⟨w', hj', hx⟩ := act_unframe hW hw hj hl h0 hs' hd
    have hw₀ : supp y.1 ⊆ D := by
      have hh := hw.supp_fst
      rw [hW _ _ _ hj.1] at hh
      exact Finset.subset_union_left.trans hh
    have hD' : D₀ ∪ supp y.1 ∪ supp (b, w') ⊆ D ∪ B := by
      rw [← base_names hI (arg_known hw.known hw.val) hw₀ hx]
      exact (Finset.union_subset (Finset.union_subset hD hw₀ |>.trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_right)).trans Finset.subset_union_left
    obtain ⟨C, x, y', p', hpath, hj'', hc, ho''⟩ := ih _ _ _ hx (hd.mono_right hD) hD' hj'
      ⟨Known.step hW hw.known hs.step, EStep.good hs.step hw.good, FMap.val_insert_self _ _ _⟩ ho'
    refine ⟨B ∪ C, x, y', p', .act hl hx (hc.mono_right Finset.subset_union_right) hpath, hj'',
      Finset.disjoint_union_left.mpr ⟨hd, hc.mono_right Finset.subset_union_left⟩, ?_⟩
    rwa [Cfg.setThr_setThr, Finset.union_assoc] at ho''

end SSA.Pool.ThreadLaws
