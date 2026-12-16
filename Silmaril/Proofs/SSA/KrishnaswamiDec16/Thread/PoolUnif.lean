module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnif.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

section Rounds

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHypRev.proof_mono (H : UnifHypRev M sem J J' sd c c' τ) {sd' : Finset 𝔸} (h : sd ⊆ sd') :
    UnifHypRev M sem J J' sd' c c' τ :=
  { H with
    hcs := H.hcs.mono (Finset.coe_subset.2 h)
    hcs' := H.hcs'.mono (Finset.coe_subset.2 h)
    hτs := H.hτs.mono (Finset.coe_subset.2 h)
    hc := fun D a p hD => H.hc D a p (h.trans hD)
    hc' := fun D a p hD => H.hc' D a p (h.trans hD) }

private theorem huniv {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.SafeDRev sem Q (fun _ => ∅) D t p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
  h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)

theorem LeRev.proof_unif_cutOff (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c')) := H.hcs'.resume
  have hloop : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr a' =>
      exact Machine.SafeDRev.dagger H.hcs' (Q := fun _ => Set.univ) H.hc' (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx) hxm
  have e : Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret (Tree.dagger c')) :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret (Tree.dagger c')).symm
  rw [e, Tree.dagger_rounds c' n (τ a)]
  exact LeRev.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (LeRev.rounds_unif H hle n hsd ha hm)
    (Machine.SafeDRev.bind hres hsd (H.safe_rounds_rmap n hsd ha hm) hloop)
    (Machine.SafeDRev.bind hres hsd (H.safe_rounds' n hsd ha hm) hloop)

end Rounds

section Rounds'

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem LeRev.proof_unif_cutBot (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret fun _ : A' =>
      (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) := by
    intro π hπ z
    cases z with
    | inl y => simp [Tree.smul_ret]
    | inr x => exact Tree.smul_bot π
  have hloop : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim Tree.ret (fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr a' => exact Machine.safeD_botRev _ _ _ _
  have e : Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret fun _ : A' => ⊥).symm
  rw [e]
  exact LeRev.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (LeRev.rounds_unif' H hle n hsd ha hm)
    (Machine.SafeDRev.bind hres hsd (H.safe_rounds' n hsd ha hm) hloop)
    (Machine.SafeDRev.bind hres hsd (H.safe_rounds_rmap n hsd ha hm) hloop)

end Rounds'

end Pool

end SSA
