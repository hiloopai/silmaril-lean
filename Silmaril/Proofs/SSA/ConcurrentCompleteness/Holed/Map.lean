module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Defs

/-! Erasure and safety of a change to unsatisfiable allocation annotations.
Uses Krishnaswami's signature maps and the safety clause for new locks. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg
open scoped ProdAlg

universe u

variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}} (f : Fml → Fml)

theorem map_bot : mapLocks f (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ :=
  Tree.mapSig_bot _ _

theorem map_ret (x : X) : mapLocks f (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) = Tree.ret x :=
  Tree.mapSig_ret _ _ _

theorem map_node (k : (thrSigF 𝔸 Fml S).Kind) (v : (thrSigF 𝔸 Fml S).Arg k)
    (κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    mapLocks f (Tree.node ⟨k, v⟩ κ) =
      Tree.node ⟨k, mapLockArg f k v⟩ fun r => mapLocks f (κ r) :=
  Tree.mapSig_node (R := (thrSigF 𝔸 Fml S).R) (R' := (thrSigF 𝔸 Fml S).R)
    (mapLockAct f) (fun _ => Equiv.refl _) ⟨k, v⟩ κ

theorem map_bind (c : Tree (thrSigF 𝔸 Fml S).R X) (κ : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    mapLocks f (Tree.bind c κ) = Tree.bind (mapLocks f c) fun x => mapLocks f (κ x) :=
  Tree.mapSig_bind _ _ c κ

theorem map_loop (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (x : X) :
    mapLocks f (Tree.dagger c x) = Tree.dagger (fun y => mapLocks f (c y)) x :=
  Tree.mapSig_dagger _ _ c x

theorem map_allocate (R : Fml) :
    mapLocks f (allocate (𝔸 := 𝔸) (S := S) R) = allocate (f R) :=
  (map_node f (.inr .newlock) R Tree.ret).trans (congrArg (Tree.node _) (funext (map_ret f)))

theorem forget_mapLocks (c : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.forget (mapLocks f c) = Tree.forget c := by
  refine Tree.eq_of_bisim (fun a b => ∃ t : Tree (thrSigF 𝔸 Fml S).R X,
    a = Tree.forget (mapLocks f t) ∧ b = Tree.forget t) ?_ ⟨c, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact Or.inl (congrArg Tree.forget (map_bot f))
  · exact Or.inl (congrArg Tree.forget (map_ret f x))
  · have he : thrSigF.forgetArg 𝔸 Fml S k (mapLockArg f k v) = thrSigF.forgetArg 𝔸 Fml S k v := by
      rcases k with k | k
      · rfl
      · cases k <;> rfl
    rw [map_node, Tree.forget_node, Tree.forget_node, he]
    exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, fun b => ⟨κ b, rfl, rfl⟩⟩))

variable [DecidableEq 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {f}

theorem smul_mapLocks (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (π : FinPerm 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    π • mapLocks f c = mapLocks f (π • c) := by
  refine Tree.smul_mapSig ?_ (fun _ _ _ => HEq.rfl) π c
  rintro ρ ⟨k, v⟩
  rcases k with k | k
  · rfl
  · cases k <;> try rfl
    exact congrArg (fun R => (⟨.inr .newlock, R⟩ : (thrSigF 𝔸 Fml S).Act)) (hf ρ v)

theorem funSupports_map [Nominal 𝔸 Y] (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    {B : Set 𝔸} {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (hk : FunSupports B k) :
    FunSupports B (fun z => mapLocks f (k z)) :=
  fun π hπ z => (smul_mapLocks hf π _).trans (congrArg _ (hk π hπ z))

variable [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem safe_node_map (hi : ∀ R, (sem R).Nonempty → f R = R)
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeD sem Q Sp D (Tree.node a κ) p) :
    mapLocks f (Tree.node a κ) = Tree.node a fun b => mapLocks f (κ b) := by
  obtain ⟨k, v⟩ := a
  have he : mapLockArg f k v = v := by
    rcases k with k | k
    · rfl
    · cases k <;> try rfl
      obtain ⟨_, q, _, hq, _⟩ := hs.unfold.newlock _ _ rfl
      exact hi _ ⟨q, hq⟩
  rw [map_node, he]

theorem safe_mapLocks (hf : ∀ (π : FinPerm 𝔸) R, f (π • R) = π • f R)
    (hi : ∀ R, (sem R).Nonempty → f R = R) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeD sem Q Sp D c p) : M.SafeD sem Q Sp D (mapLocks f c) p := by
  refine ⟨fun Q Sp D d p => ∃ c, M.SafeD sem Q Sp D c p ∧ d = mapLocks f c, ⟨c, hs, rfl⟩, ?_⟩
  rintro Q Sp D _ p ⟨c, hc, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [map_bot]
    exact Machine.safeDF_bot
  · rw [map_ret]
    exact Machine.safeDF_ret hc.unfold.sup (hc.unfold.ret _ rfl)
  · have hsup : Supports (↑D : Set 𝔸) (mapLocks f (Tree.node a κ)) :=
      fun π hπ => (smul_mapLocks hf π _).trans (congrArg _ (hc.unfold.sup π hπ))
    rw [safe_node_map hi hc] at hsup ⊢
    exact Machine.SafeDF.node_map hsup hc.unfold id
      (fun _ _ _ _ hr => ⟨_, hr, rfl⟩) (fun _ _ _ _ _ hr => ⟨_, hr, rfl⟩)

end SSA.ConcurrentCompleteness.Proofs
