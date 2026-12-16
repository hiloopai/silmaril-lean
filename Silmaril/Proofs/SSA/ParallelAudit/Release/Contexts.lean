module

public import Silmaril.Proofs.SSA.ParallelAudit.Release.Map
public import Silmaril.SSA.ConcurrentCompleteness.Holed.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! Adapted from Silmaril's `ConcurrentCompleteness/Holed` proofs,
based on **Neel Krishnaswami**'s P4 induction. See NOTICES/KrishnaswamiSSA.
At every certified subtree the distinguished allocation is impossible.
Uncertified branches can still inspect the filling. Compare each real
substitution with its reading of a common tree, using open equivalence. -/

public section

universe u

namespace SSA.Pool.ReleaseProofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}}
local notation "U" => thrSigF 𝔸 Fml S
local notation "Tr" => Tree (ActSig.R (thrSigF 𝔸 Fml S))

section Fixed

variable [DecidableEq 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {f : Fml → Option S.Act} (bit : Bool)

theorem funSupports_map [Nominal 𝔸 Y] (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = (f R).map (π • ·))
    {B : Set 𝔸} {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (hk : FunSupports B k) :
    FunSupports B (fun z => restore f bit (k z)) :=
  fun π hπ z => (smul_map bit hf π _).trans (congrArg _ (hk π hπ z))

variable [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem safe_node_map (hi : ∀ R, (sem R).Nonempty → f R = none)
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeD sem Q Sp D (Tree.node a κ) p) :
    restore f bit (Tree.node a κ) = Tree.node a fun b => restore f bit (κ b) := by
  obtain ⟨k, v⟩ := a
  have he : tag f (⟨k, v⟩ : (U).Act) = none := by
    rcases k with k | k
    · rfl
    · cases k <;> try rfl
      obtain ⟨_, q, _, hq, _⟩ := hs.unfold.newlock _ _ rfl
      exact hi _ ⟨q, hq⟩
  rw [map_node, he]
  rfl

theorem safe_restore (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = (f R).map (π • ·))
    (hi : ∀ R, (sem R).Nonempty → f R = none) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeD sem Q Sp D c p) : M.SafeD sem Q Sp D (restore f bit c) p := by
  refine ⟨fun Q Sp D d p => ∃ c, M.SafeD sem Q Sp D c p ∧ d = restore f bit c, ⟨c, hs, rfl⟩, ?_⟩
  rintro Q Sp D _ p ⟨c, hc, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [map_bot]
    exact Machine.safeDF_bot
  · rw [map_ret]
    exact Machine.safeDF_ret hc.unfold.sup (hc.unfold.ret _ rfl)
  · have hsup : Supports (↑D : Set 𝔸) (restore f bit (Tree.node a κ)) :=
      fun π hπ => (smul_map bit hf π _).trans (congrArg _ (hc.unfold.sup π hπ))
    rw [safe_node_map bit hi hc] at hsup ⊢
    exact Machine.SafeDF.node_map hsup hc.unfold id
      (fun _ _ _ _ hr => ⟨_, hr, rfl⟩) (fun _ _ _ _ _ hr => ⟨_, hr, rfl⟩)

private def Related (f : Fml → Option S.Act) (bit : Bool) (c d : Tr X) : Prop :=
  d = restore f bit c ∨ c = restore f bit d

variable {c d : Tree (thrSigF 𝔸 Fml S).R X} (hi : ∀ R, (sem R).Nonempty → f R = none)

include hi

private theorem related_bot (hr : Related f bit c d) (hs : M.SafeD sem (fun _ => Set.univ) Sp D d p)
    (hc : c = ⊥) : d = ⊥ := by
  rcases hr with rfl | rfl
  · rw [hc, map_bot]
  · rcases Tree.cases d with bot | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact bot
    · rw [map_ret] at hc
      exact (Tree.bot_ne_ret _ hc.symm).elim
    · rw [safe_node_map bit hi hs] at hc
      exact (Tree.bot_ne_node _ _ hc.symm).elim

private theorem forward_head (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p) (hc : c ≠ ⊥) :
    Head (Related f bit) Eq c (restore f bit c) := by
  rcases Tree.cases c with h | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (hc h).elim
  · rw [map_ret]
    exact .ret rfl
  · rw [safe_node_map bit hi hs]
    exact .node (fun _ => Or.inl rfl)

private theorem both_heads {σ τ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (hr : PRel (Related f bit) Eq σ τ) (hs : Good M sem D σ g) (ht : Good M sem D τ g)
    {t : 𝔸} (hc : σ.pool.val t = some (c, p)) (hd : τ.pool.val t = some (d, p))
    (hn : c ≠ ⊥) : Head (Related f bit) Eq c d := by
  obtain ⟨d', hd', h⟩ := hr.thr hc
  have : d' = d := congrArg Prod.fst (Option.some.inj (hd'.symm.trans hd))
  subst d'
  rcases h with rfl | rfl
  · exact forward_head bit hi (hs.safe _ _ _ hc) hn
  · have hn' : d ≠ ⊥ := fun h => hn (by rw [h, map_bot])
    have hv := (forward_head bit hi (ht.safe _ _ _ hd) hn').flip
    generalize restore f bit d = e at hv ⊢
    cases hv with
    | ret h => exact .ret h.symm
    | node h => exact .node (fun b => (h b).symm)

private theorem related_poolLe (E : Pool.Env 𝔸 W Fml X) {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hr : PRel (Related f bit) Eq σ τ) (hs : Good M sem D σ (E.part q))
    (ht : Good M sem D τ (E.part q)) : PoolLe M sem E D σ τ q := by
  let R := fun (_ : ℕ) (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) =>
    v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PRel (Related f bit) Eq u.2.1 v.2.1 ∧
      Good M sem u.1 u.2.1 (E.part u.2.2) ∧ Good M sem v.1 v.2.1 (E.part v.2.2)
  refine PoolLe.of_isim (R := R) (n := 0) ?_ (fun _ _ _ h => ⟨h.2.1, h.2.2.1.eq_of_dom_empty⟩)
    ⟨rfl, rfl, hr, hs, ht⟩
  constructor
  · rintro _ ⟨D, σ, q⟩ ⟨D', τ, q'⟩ u' ⟨rfl, rfl, h, hσ, hτ⟩ hu
    cases hu with
    | mk hz hst hd =>
      obtain ⟨τ', hv, h'⟩ := hst.rel h (fun _ _ _ hc he hn => both_heads bit hi h hσ hτ hc he hn)
      have h₁ := EStep.mk hz hst hd
      have h₂ := EStep.mk (h.fitsAt hz) hv hd
      exact Or.inl ⟨0, _, _, h₂, .refl, rfl, rfl, h', h₁.good hσ, h₂.good hτ⟩
  · rintro _ ⟨D, σ, q⟩ ⟨D', τ, q'⟩ b u' ⟨rfl, rfl, h, hσ, hτ⟩ hu
    cases hu with
    | mk hz hm he hfit hd =>
      obtain ⟨l', τ', hv, h', hl⟩ := he.rel h
      have el : ∀ {l l' : MvLbl 𝔸 W Fml X}, LRel Eq l l' → l' = l := by
        intro _ _ hr
        cases hr <;> simp_all only
      rw [el hl] at hv
      have h₁ := EMove.mk (mv := fun q B N l q' => E.move q B N l b q') hz hm he hfit hd
      have h₂ := EMove.mk (mv := fun q B N l q' => E.move q B N l b q')
        (h.fitsAt hz) hm hv (h'.fits_iff.mpr hfit) hd
      exact ⟨0, b, _, h₂, id, rfl, rfl, h', h₁.good hσ, h₂.good hτ⟩
  · rintro _ u v ⟨_, _, h, _, htG⟩ ⟨t, p, hb⟩
    obtain ⟨d, ht, hd⟩ := h.thr hb
    exact ⟨v, .refl, t, p, related_bot bit hi hd (htG.safe _ _ _ ht) rfl ▸ ht⟩

private theorem related_le (hr : Related f bit c d)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (ht : M.SafeD sem (fun _ => Set.univ) Sp D d p) : LeS M sem Sp D c d p := by
  refine ⟨hs, ht, showsLeS_iff.mpr ?_⟩
  intro E _ G q t T o hD _ ho hF
  have h := prel_one_of T t hr p o
  exact related_poolLe bit hi E h (good_one_of_safeD hs hD ho hF)
    (good_one_of_safeD ht hD ho (h.fits_iff.mpr hF))

theorem equiv_restore (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = (f R).map (π • ·))
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hc : M.SafeD sem Q Sp D c p) :
    EquivS M sem Sp D c (restore f bit c) p := by
  have hs := hc.conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) fun _ => Set.Subset.rfl
  have ht := safe_restore bit hf hi hs
  exact ⟨related_le bit hi (Or.inl rfl) hs ht, related_le bit hi (Or.inr rfl) ht hs⟩

end Fixed

variable {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {X : Type u} [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {s : Finset 𝔸} {r m : Fill 𝔸 S Fml H} {f : Fml → Option S.Act} (bit : Bool)

include hW hM hE hI hsem

/-- Evaluate the program at a common marker filling, then restore the desired terminal action. The marker needs a support but need not have the type of the hole. -/
theorem holed_map (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = (f R).map (π • ·))
    (hi : ∀ R, (sem R).Nonempty → f R = none)
    (hr : Fill.Has M sem ty s r) (hm : Fill.Supports s m)
    (he : ∀ k γ, restore f bit (m k γ) = r k γ)
    (h : Holed M sem ty Φ Q Sp D p) (hs : s ⊆ D) :
    M.SafeD sem Q Sp D (restore f bit (Φ m)) p ∧ EquivS M sem Sp D (Φ r) (restore f bit (Φ m)) p := by
  induction h with
  | tree hc => exact ⟨safe_restore bit hf hi hc, equiv_restore bit hi hf hc⟩
  | @hole k γ Q Sp _ _ _ _ hj hp hγ hp₁ hQ =>
    dsimp only
    rw [he]
    have hc := Holed.safe (Sp := Sp) hr (.hole hj hp hγ hp₁ hQ) hs
    exact ⟨hc, LeS.refl (hc.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)),
      LeS.refl (hc.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))⟩
  | conseq _ hQ hS ih =>
    obtain ⟨hc, hl, hu⟩ := ih hs
    exact ⟨hc.conseq hQ hS, hl.stop_mono hS, hu.stop_mono hS⟩
  | @bind _ _ _ _ _ Sp _ _ _ _ _ _ hQ hSp hsΨ hΨ hΦ _ ihΦ ihΨ =>
    dsimp only
    rw [map_bind]
    have hsd := Finset.union_subset hsΨ hs
    have hk := hΨ s r hr.1
    have hk' := funSupports_map bit hf (hΨ s m hm)
    obtain ⟨ht, hab⟩ := ihΦ hs
    have hc := (Holed.safe hr hΦ hs).conseq (fun _ => subset_rfl)
      (fun E => Set.empty_subset (Sp E))
    have hc' := ht.conseq (fun _ => subset_rfl) (fun E => Set.empty_subset (Sp E))
    have ha := LeS.bind_right hW hM hE hI hsem hQ hSp hk hk' hsd hc
      fun E z p hd hz hp => (ihΨ E z p hd hz hp (hs.trans hd)).2.1
    have hb := LeS.bind_right hW hM hE hI hsem hQ hSp hk' hk hsd hc
      fun E z p hd hz hp => (ihΨ E z p hd hz hp (hs.trans hd)).2.2
    have ht' := Machine.SafeD.bind hk' hsd hc'
      fun E z p hd hz hp => (ihΨ E z p hd hz hp (hs.trans hd)).1
    have hc'' := Pool.Equiv.bind_left hW hM hE hI hsem hk' hsd hab ha.safe'
      (ht'.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))
    exact ⟨ht', ha.trans hc''.1, hc''.2.trans hb⟩
  | fork hP hpc hj hsK hact hK hc hp ihc ihp =>
    dsimp only
    erw [map_node, show tag f (⟨.inr .fork, _⟩ : (thrSigF 𝔸 Fml S).Act) = none from rfl, Option.elim_none]
    have hsd := Finset.union_subset hsK hs
    have hk := funSupports_map bit hf (hK s m hm)
    have hF := Holed.fork (M := M) (ty := ty) hP hpc hj hsK hact hK hc hp
    have ha := Holed.safe hr hF hs
    have hb := Machine.safeD_fork (supports_node_fun hact hk hsd) hP hpc hj fun a ha =>
      ⟨(ihc a ha _ _ hpc hj (hs.trans (Finset.subset_insert ..))).1,
        fun v hv => (ihp a ha _ _ v hpc hj hv (hs.trans (Finset.subset_insert ..))).1⟩
    have sa := ha.conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ => subset_rfl)
    have sb := hb.conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ => subset_rfl)
    refine ⟨hb, LeS.fork hW hM hE hI hsem sa sb ?_ ?_, LeS.fork hW hM hE hI hsem sb sa ?_ ?_⟩
    · exact fun a ha c p hc hj => (ihc a ha c p hc hj (hs.trans (Finset.subset_insert ..))).2.1
    · exact fun a ha c p v hc hj hv => (ihp a ha c p v hc hj hv (hs.trans (Finset.subset_insert ..))).2.1
    · exact fun a ha c p hc hj => (ihc a ha c p hc hj (hs.trans (Finset.subset_insert ..))).2.2
    · exact fun a ha c p v hc hj hv => (ihp a ha c p v hc hj hv (hs.trans (Finset.subset_insert ..))).2.2
  | loop hJ hsC hC hc ha hmem ih =>
    dsimp only
    rw [map_loop]
    have hk := hC s r hr.1
    have hk' := funSupports_map bit hf (hC s m hm)
    have hd := Finset.union_subset hsC hs
    refine ⟨Machine.SafeD.dagger hk' ?_ hd ha hmem, Pool.Equiv.dagger hW hM hE hI hsem hJ hk hk'
      ?_ ?_ ?_ hd ha hmem⟩
    · exact fun E a p hs ha hp => (ih E a p (Finset.subset_union_left.trans hs) ha hp
        (Finset.subset_union_right.trans hs)).1
    · exact fun E a p hs ha hp => (Holed.safe hr (hc E a p (Finset.subset_union_left.trans hs) ha hp)
        (Finset.subset_union_right.trans hs)).conseq (fun _ => sumPost_subset_univ) (fun _ => subset_rfl)
    · exact fun E a p hs ha hp => (ih E a p (Finset.subset_union_left.trans hs) ha hp
        (Finset.subset_union_right.trans hs)).1.conseq (fun _ => sumPost_subset_univ) (fun _ => subset_rfl)
    · exact fun E a p hs ha hp => (ih E a p (Finset.subset_union_left.trans hs) ha hp
        (Finset.subset_union_right.trans hs)).2

end SSA.Pool.ReleaseProofs
