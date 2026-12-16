module

public import Silmaril.SSA.Krishnaswami.Par.SafeSpawn.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.SafeSpawn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SafeSpawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

/-- The frame rule: a part that the thread does not use is left as it is. -/
theorem Safe.frame {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h f k : W}
    {Q : Finset 𝔸 → Set (X × W)} (hs : M.Safe I D c h Q) (hj : Join h f k) :
    M.Safe I D c k (framePost Q f) :=
  Safe.proof_frame hs hj

section Race

variable {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]

/-- The rule of `race`: a safe thread beside a safe main tree. -/
theorem Safe.race (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z}
    {h₁ h₂ k : W} {T : Finset 𝔸 → Set (U × W)} {Q : Finset 𝔸 → Set (Z × W)}
    (hT : Monotone T) (hQ : Monotone Q) (s₁ : M.Safe I D t h₁ T) (s₂ : M.Safe I D d h₂ Q)
    (hj : Join h₁ h₂ k) : M.Safe I D (𝒮.race t d) k (racePost M I T Q) :=
  Safe.proof_race 𝒮 hT hQ s₁ s₂ hj

end Race

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem monotone_thPost : Monotone (thPost 𝔸 W) :=
  proof_monotone_thPost

omit [Nominal 𝔸 X] in
theorem monotone_spawnPost {I : Set W} {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) :
    Monotone (spawnPost M I Q) :=
  proof_monotone_spawnPost hQ

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem supports_ret_unit (D : Finset 𝔸) :
    Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) :=
  proof_supports_ret_unit D

/-- A thread that has ended is safe with nothing. -/
theorem safe_ret_unit (I : Set W) (D : Finset 𝔸) :
    M.Safe I D (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) emp (thPost 𝔸 W) :=
  proof_safe_ret_unit I D

/-- Two safe threads as one. -/
theorem Safe.join2 (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {t₁ t₂ : Tree S.R PUnit.{u + 1}}
    {h₁ h₂ k : W} (s₁ : M.Safe I D t₁ h₁ (thPost 𝔸 W)) (s₂ : M.Safe I D t₂ h₂ (thPost 𝔸 W))
    (hj : Join h₁ h₂ k) : M.Safe I D (𝒮.join2 t₁ t₂) k (thPost 𝔸 W) :=
  Safe.proof_join2 𝒮 s₁ s₂ hj

/-- `spawn`: the region gives its part to the thread. -/
theorem Safe.spawn {I : Set W} {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {h : W}
    (s : M.Safe I D t h (thPost 𝔸 W)) :
    M.Safe I D (Sched.spawnR 𝔸 t) h (spawnPost M I (thPost 𝔸 W)) :=
  Safe.proof_spawn s

/-- A region that does not spawn. -/
theorem Safe.lift {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (s : M.Safe I D c h Q) :
    M.Safe I D (Sched.lift 𝔸 c) h (spawnPost M I Q) :=
  Safe.proof_lift s

omit [Infinite 𝔸] in
/-- A support of `ret (x, t)` supports `ret x` and `t`. -/
theorem supports_ret_pair {D : Finset 𝔸} {x : X} {t : Th 𝔸 S}
    (h : Supports (↑D : Set 𝔸) (Tree.ret (x, t) : Tree S.R (X × Th 𝔸 S))) :
    Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) ∧ Supports (↑D : Set 𝔸) t :=
  proof_supports_ret_pair h

theorem Sched.smul_after (𝒮 : M.Sched) (π : FinPerm 𝔸) (q : (Y × Th 𝔸 S) × Th 𝔸 S) :
    π • (𝒮.after q : Tree S.R (Y × Th 𝔸 S)) = 𝒮.after (π • q) :=
  Sched.proof_smul_after 𝒮 π q

/-- What `;;` does after its region is supported by what supports `k`. -/
theorem Sched.funSupports_seqS (𝒮 : M.Sched) {k : X → Tree S.R (Y × Th 𝔸 S)} {sk : Finset 𝔸}
    (hk : FunSupports (↑sk : Set 𝔸) k) :
    FunSupports (↑sk : Set 𝔸) fun p : X × Th 𝔸 S =>
      Tree.bind (𝒮.race p.2.1 (k p.1)) 𝒮.after :=
  Sched.proof_funSupports_seqS 𝒮 hk

/-- `;;`: what follows is safe from the postcondition of the result, and runs beside the
threads of the region. -/
theorem Safe.seqS (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)}
    {k : X → Tree S.R (Y × Th 𝔸 S)} {h : W} {Q : Finset 𝔸 → Set (X × W)}
    {Q' : Finset 𝔸 → Set (Y × W)} (hQ' : Monotone Q') {sk : Finset 𝔸}
    (hk : FunSupports (↑sk : Set 𝔸) k) (hsk : sk ⊆ D) (hc : M.Safe I D c h (spawnPost M I Q))
    (hkS : ∀ D' x h', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree S.R X) →
      (x, h') ∈ Q D' → M.Safe I D' (k x) h' (spawnPost M I Q')) :
    M.Safe I D (𝒮.seqS c k) h (spawnPost M I Q') :=
  Safe.proof_seqS 𝒮 hQ' hk hsk hc hkS

/-- A closed region: its threads run to their end, and nothing of them is left. -/
theorem Safe.close {I : Set W} {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) (hc : M.Safe I D c h (spawnPost M I Q)) :
    M.Safe I D (Sched.close c) h Q :=
  Safe.proof_close hQ hc

/-! ## A loop whose body spawns -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y] [NomSepAlg 𝔸 W] in
theorem monotone_sumPost {Q : Finset 𝔸 → Set (Y × W)} {J : Finset 𝔸 → Set (X × W)}
    (hQ : Monotone Q) (hJ : Monotone J) : Monotone fun D => sumPost (Q D) (J D) :=
  proof_monotone_sumPost hQ hJ

omit [Infinite 𝔸] in
theorem smul_turn (π : FinPerm 𝔸) (q : (Y ⊕ X) × Th 𝔸 S) :
    π • (turn q : Tree S.R ((Y × Th 𝔸 S) ⊕ (X × Th 𝔸 S))) = turn (π • q) :=
  proof_smul_turn π q

/-- The rule for a loop whose body spawns.  The invariant is about the value; the threads of
the turns so far are safe with the rest of the state. -/
theorem Safe.iterS (𝒮 : M.Sched) {I : Set W} {c : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × W)}
    {J : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) (hJ : Monotone J)
    (hc : ∀ D x h, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) → (x, h) ∈ J D →
      M.Safe I D (c x) h (spawnPost M I fun D => sumPost (Q D) (J D)))
    {D : Finset 𝔸} {p : X × Th 𝔸 S} {h : W} (hsc : sc ⊆ D)
    (hp : Supports (↑D : Set 𝔸) (Tree.ret p : Tree S.R (X × Th 𝔸 S)))
    (hm : (p, h) ∈ spawnPost M I J D) : M.Safe I D (𝒮.iterS c p) h (spawnPost M I Q) :=
  Safe.proof_iterS 𝒮 hcs hQ hJ hc hsc hp hm

/-- A closed program whose region is safe has a triple. -/
theorem Sched.close_triple (hE : M.Equivariant) {I : Set W} {sI sQ : Finset 𝔸}
    (hI : Supports (↑sI : Set 𝔸) I) {Q : Set (X × W)} (hQ : Supports (↑sQ : Set 𝔸) Q)
    {P : Set W} {c : Tree S.R (X × Th 𝔸 S)}
    (H : ∀ h ∈ P, ∃ D, M.Safe I D c h (spawnPost M I fun _ => Q)) :
    M.Triple (Sched.close c) (star P I) (starPost Q I) :=
  Safe.triple hE hI hQ fun h hh => by
    obtain ⟨D, hs⟩ := H h hh
    exact ⟨D, hs.close monotone_const⟩

end Machine

end SSA
