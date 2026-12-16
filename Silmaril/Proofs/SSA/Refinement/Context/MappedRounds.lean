module

public import Silmaril.SSA.Refinement.Context.Sync.Thms
public import Silmaril.SSA.Refinement.Context.Resume.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms

/-! Finite rounds for Neel Krishnaswami’s mapped loop law. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

private theorem toDomain {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.SafeDRev sem Q (fun _ => ∅) D t p) : NoFault.Domain M sem (fun _ => ∅) D t p :=
  NoFault.Domain.of_safe (h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))

-- Both inductions use the same intermediate tree. Only the order of composing
-- the two comparisons changes when the body comparison is reversed.
private def directed (reverse : Bool) (D : Finset 𝔸)
    (x y : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (p : Part 𝔸 W Fml) : Prop :=
  match reverse with
  | false => NoFault.LeS M sem (fun _ => ∅) D x y p
  | true => NoFault.LeS M sem (fun _ => ∅) D y x p

private theorem iterate (reverse : Bool) (H : UnifHypRev M sem J J' sd c c' τ)
    (body : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      directed (M := M) (sem := sem) reverse D ((c a).bind (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (sub : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D) :
    directed (M := M) (sem := sem) reverse D
      ((Tree.rounds c n a).bind (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p := by
  induction n generalizing D a p with
  | zero =>
    have same : (Tree.rounds c 0 a).bind (Tree.rmap τ) = Tree.rounds c' 0 (τ a) :=
      Tree.ret_bind _ _
    rw [same]
    cases reverse <;> exact NoFault.On.refl (toDomain (H.safe_rounds' 0 sub ha mem))
  | succ n ih =>
    let done := fun y : Y => (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    let next := Sum.elim done (Tree.rounds c' n)
    have names : FunSupports (↑sd : Set 𝔸) next := funSupports_round (funSupports_rounds H.hcs' n)
    have src := H.hc D a p sub ha mem
    have target := toDomain (H.safe_rounds' (n + 1) sub ha mem)
    have source := toDomain (H.safe_rounds_rmap (n + 1) sub ha mem)
    have typed : M.SafeDRev sem (fun B => sumPost Set.univ (J' B)) (fun _ => ∅) D
        (((c a).bind (Tree.rmap τ)).bind next) p := by
      apply Machine.SafeDRev.bind names sub (H.safe_rmap sub src)
      intro B x p' ext hx ok
      cases x with
      | inl y => exact Machine.safeD_retRev hx trivial
      | inr b => exact safeD_roundsRev H.hcs' H.hc' n (sub.trans ext) (Machine.supports_ret_inr.mp hx) ok
    have mid := toDomain typed
    have mid' := mid
    unfold next at mid'
    rw [Tree.rmap_bind] at mid'
    have mono : ∀ B K, B ⊆ K →
        sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J B) ⊆ sumPost Set.univ (J K) := by
      rintro B K ext ⟨x, p'⟩ hx
      cases x with
      | inl _ => exact trivial
      | inr _ => exact H.hJ B K ext hx
    have rest : ∀ B z p', D ⊆ B →
        Supports (↑B : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
        (z, p') ∈ sumPost Set.univ (J B) → directed (M := M) (sem := sem) reverse B
          (Sum.elim done (fun b => (Tree.rounds c n b).bind (Tree.rmap τ)) z)
          (Sum.elim done (fun b => Tree.rounds c' n (τ b)) z) p' := by
      intro B z p' ext hz ok
      cases z with
      | inl y =>
        have safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) B (done y) p' :=
          Machine.safeD_retRev (Machine.supports_ret_inl.mpr (Machine.supports_ret_inl.mp hz)) trivial
        cases reverse <;> exact NoFault.On.refl (toDomain safe)
      | inr b => exact ih (sub.trans ext) (Machine.supports_ret_inr.mp hz) ok
    rw [Tree.rounds_succ_rmap] at source ⊢
    have first := body D a p sub ha mem
    cases reverse with
    | false =>
      have head := Context.bind_left H.hW H.hM H.hE H.hI H.hsem names sub first mid target
      unfold next at head
      rw [Tree.rmap_bind] at head
      exact (Context.bind_right H.hW H.hM H.hE H.hI H.hsem mono (fun _ _ _ => subset_rfl)
        src source mid' rest).trans head
    | true =>
      have head := Context.bind_left H.hW H.hM H.hE H.hI H.hsem names sub first target mid
      unfold next at head
      rw [Tree.rmap_bind] at head
      exact head.trans (Context.bind_right H.hW H.hM H.hE H.hI H.hsem mono (fun _ _ _ => subset_rfl)
        src mid' source rest)

theorem rounds_map (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p :=
  iterate false H hle n hsd ha hm

theorem rounds_back (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  iterate true H hle n hsd ha hm

end SSA.Refinement.Context.Proofs
