module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Defs
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Map
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Simulation

/-! Substitution for programs that inspect the filling on unconstrained branches.
The induction adapts Neel Krishnaswami's P4 proof in Thread/PoolHoles.lean. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {X : Type u} [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Additional known names can be used with any monotone weakening of the postconditions. -/
theorem holed_weaken (h : Holed M sem ty Φ Q Sp D p) :
    ∀ {G Q' Sp'}, D ⊆ G → Monotone Q' → Monotone Sp' →
      (∀ E, Q E ⊆ Q' E) → (∀ E, Sp E ⊆ Sp' E) → Holed M sem ty Φ Q' Sp' G p := by
  induction h <;> intro G Q' Sp' hG hQ hS hq hs
  case tree hc =>
    exact .tree (hc.weaken hG (fun _ _ he => (hq _).trans (hQ he))
      (fun _ _ he => (hs _).trans (hS he)))
  case hole hj hp hγ hp₁ hr =>
    exact .hole hj hp (hγ.trans hG) (hp₁.trans hG) (fun E => (hr E).trans (hq E))
  case bind hm _ hk hf _ hc ih _ =>
    exact .bind hm (fun _ _ h => hS h) (hk.trans hG) hf
      (ih hG (fun _ _ he => hm _ _ he) monotone_const (fun _ => subset_rfl) (fun _ => subset_rfl))
      (fun E z p he hz hp => .conseq (hc E z p (hG.trans he) hz hp) hq hs)
  case fork hp hpc hj hK ha hsup _ _ ihc ihp =>
    refine .fork hp hpc hj (hK.trans hG) (ha.mono (Finset.coe_subset.mpr hG)) hsup ?_ ?_
    · exact fun a ha pc pp hc hj => ihc a (fun hx => ha (hG hx)) pc pp hc hj
        (Finset.insert_subset_insert _ hG) monotone_const monotone_const
        (fun _ => subset_rfl) (fun _ => subset_rfl)
    · exact fun a ha pc pp v hc hj hv => ihp a (fun hx => ha (hG hx)) pc pp v hc hj hv
        (Finset.insert_subset_insert _ hG) hQ hS hq hs
  case loop hJ hsC hC hc ha hm _ =>
    exact .conseq (.loop hJ (hsC.trans hG) hC hc (ha.mono (Finset.coe_subset.mpr hG))
      (hJ _ _ hG hm)) hq hs
  case conseq _ hu hv ih =>
    exact ih hG hQ hS (fun E => (hu E).trans (hq E)) (fun E => (hv E).trans (hs E))

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {s : Finset 𝔸} {r m : Fill 𝔸 S Fml H} {f : Fml → Fml}

include hW hM hE hI hsem

/-- Evaluate the program at a common marker filling, then restore the desired allocation
annotations. The marker needs a support but need not have the type of the hole. -/
theorem holed_map (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hi : ∀ R, (sem R).Nonempty → f R = R)
    (hr : Fill.Has M sem ty s r) (hm : Fill.Supports s m)
    (he : ∀ k γ, mapLocks f (m k γ) = r k γ)
    (h : Holed M sem ty Φ Q Sp D p) (hs : s ⊆ D) :
    M.SafeD sem Q Sp D (mapLocks f (Φ m)) p ∧ EquivS M sem Sp D (Φ r) (mapLocks f (Φ m)) p := by
  induction h with
  | tree hc => exact ⟨safe_mapLocks hf hi hc, equiv_mapLocks hi hf hc⟩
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
    have hk' := funSupports_map hf (hΨ s m hm)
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
    erw [map_node]
    have hsd := Finset.union_subset hsK hs
    have hk := funSupports_map hf (hK s m hm)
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
    have hk' := funSupports_map hf (hC s m hm)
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

variable [Nonempty Fml] {sm : Finset 𝔸}

private theorem out_marker (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hi : ∀ R, (sem R).Nonempty → f R = R)
    (hr : Fill.Has M sem ty s r) (hm : Fill.Supports sm m)
    (he : ∀ k γ, mapLocks f (m k γ) = r k γ) {h g w : W}
    (hc : Holed M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hs : s ⊆ D)
    (hh : supp h ⊆ D) (hg : supp g ⊆ D) (hj : Join h g w) :
    M.withSched.out (run (St.init (Tree.forget (Φ r)))) w =
      M.withSched.out (run (St.init (Tree.forget (Φ m)))) w := by
  have hd : D ⊆ D ∪ sm := Finset.subset_union_left
  have hr' : Fill.Has M sem ty (D ∪ sm) r :=
    ⟨fun k π hπ => hr.1 k π (fun a ha => hπ a (hd (hs ha))),
      fun k γ E p hE => hr.2 k γ E p ((hs.trans hd).trans hE)⟩
  have hm' : Fill.Supports (D ∪ sm) m := fun k π hπ =>
    hm k π (fun a ha => hπ a (Finset.mem_union_right _ ha))
  have hw := holed_weaken hc (Q' := fun _ => Set.univ) hd monotone_const monotone_const
    (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have hu := (holed_map hW hM hE hI hsem hf hi hr' hm' he hw subset_rfl).2
  have ht := (Pool.Equiv.out_closed hE hI hW hu (hh.trans hd) (hg.trans hd) hj).1
  rwa [forget_mapLocks] at ht

/-- A common finitely supported tree family whose unsatisfiable lock annotations
can be replaced to obtain either valid filling suffices for closed equality. -/
theorem ctxEq_of_marker {r' : Fill 𝔸 S Fml H} {f' : Fml → Fml}
    (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hf' : ∀ (π : FinPerm 𝔸) R, f' (π • R) = π • f' R)
    (hi : ∀ R, (sem R).Nonempty → f R = R) (hi' : ∀ R, (sem R).Nonempty → f' R = R)
    (hr : Fill.Has M sem ty s r) (hr' : Fill.Has M sem ty s r') (hm : Fill.Supports sm m)
    (he : ∀ k γ, mapLocks f (m k γ) = r k γ) (he' : ∀ k γ, mapLocks f' (m k γ) = r' k γ) :
    Fill.CtxEq M sem ty s r r' := by
  refine ⟨hr, hr', fun _ _ _ _ _ _ _ _ hc hs hh hg hj => ?_⟩
  exact (out_marker hW hM hE hI hsem hf hi hr hm he hc hs hh hg hj).trans
    (out_marker hW hM hE hI hsem hf' hi' hr' hm he' hc hs hh hg hj).symm

end SSA.ConcurrentCompleteness.Proofs
