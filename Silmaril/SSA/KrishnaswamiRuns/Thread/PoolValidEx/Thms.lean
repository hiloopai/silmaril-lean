module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidEx.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolValidEx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidEx.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {P : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {x : X} {p p₁ : Part 𝔸 W Fml} {D : Finset 𝔸}

omit [Infinite 𝔸] in
/-- It is supported by names that support `P` and `r`. -/
theorem supports_fjThen {s : Set 𝔸} (hP : Supports s P) (hr : Supports s r) :
    Supports s (fjThen P κs r) :=
  proof_supports_fjThen hP hr

/-- It is safe with a part of `P` for a postcondition, if `r` is with every part of `P`. -/
theorem fjThen_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjThen P κs r))
    (hr : ∀ D', D ⊆ D' → ∀ p' ∈ sem P, M.SafeDRev sem Q Sp D' r p') :
    M.SafeDRev sem Q Sp D (fjThen P κs r) p :=
  proof_fjThen_safeD hP hp hsup hr

/-- **It is valid on runs** with a part `p` of `P` for a postcondition, if `r` is safe for it with `p`, and
safe for any result with every part of `P`. -/
theorem fjThen_validRuns (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hmono : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂)
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjThen P κs r))
    (hr : ∀ D', D ⊆ D' → ∀ p' ∈ sem P, M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' r p')
    (hrp : M.SafeDRev sem Post (fun _ => ∅) D r p) :
    ValidRuns M sem Post (fun _ => ∅) D (fjThen P κs r) p :=
  proof_fjThen_validRuns hW hE hsem hmono hPost hP hp hsup hr hrp

/-- **`fork[P, P] c (a. join a; r)` is not safe** with a part `p` of `P` for a postcondition, if `r` is not
safe for it with some part of `P`, whatever the body `c`: after the `join`, safety asks the rest from every
part of `P`. -/
theorem fork_join_not_safeD {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hp : p ∈ sem P) (hp₁ : p₁ ∈ sem P)
    (hne : ∀ D', ¬ M.SafeDRev sem Q Sp D' r p₁) :
    ¬ M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, P)⟩ (fjK κs c r)) p :=
  proof_fork_join_not_safeD hp hp₁ hne

/-- **`fjThen P r` is not safe** with `p` for a postcondition, if `r` is not safe for it with some part of
`P`. -/
theorem fjThen_not_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hp : p ∈ sem P) (hp₁ : p₁ ∈ sem P)
    (hne : ∀ D', ¬ M.SafeDRev sem Q Sp D' r p₁) :
    ¬ M.SafeDRev sem Q Sp D (fjThen P κs r) p :=
  fork_join_not_safeD hp hp₁ hne

/-- **`fork[P, P] (ret ()) (a. join a; ret x)` is valid on runs** with a part `p` of `P`, for the postcondition
"the part at the end is `p`". -/
theorem fjRet_validRuns (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hP : Precise sem P) (hp : p ∈ sem P)
    (hsup : Supports (↑D : Set 𝔸) (fjThen P κs (Tree.ret x)))
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    ValidRuns M sem (fun _ => {e | e.2 = p}) (fun _ => ∅) D (fjThen P κs (Tree.ret x)) p :=
  fjThen_validRuns hW hE hsem (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ _ _ h => h) hP hp hsup
    (fun _ hD _ _ => Machine.safeD_retRev (hx.mono (Finset.coe_subset.2 hD)) trivial)
    (Machine.safeD_retRev hx rfl)

/-- **It is not safe** with `p` for that postcondition, if `P` has another part. -/
theorem fjRet_not_safeD (hp : p ∈ sem P) (hp₁ : p₁ ∈ sem P) (hne : p₁ ≠ p) :
    ¬ M.SafeDRev sem (fun _ => {e | e.2 = p}) (fun _ => ∅) D (fjThen P κs (Tree.ret x)) p :=
  fjThen_not_safeD hp hp₁ fun _ hs => hne (hs.unfold.ret x rfl)

omit [Infinite 𝔸] in
/-- It is supported by names that support `P` and `x`. -/
theorem supports_fjBot {s : Set 𝔸} (hP : Supports s P) (hx : Supports s x) :
    Supports s (fjBot P κs x) :=
  proof_supports_fjBot hP hx

/-- It is safe with a part of `P`, for a postcondition that has `x` with every part of `P`. -/
theorem fjBot_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjBot P κs x))
    (hQ : ∀ D', ∀ p' ∈ sem P, (x, p') ∈ Q D') :
    M.SafeDRev sem Q Sp D (fjBot P κs x) p :=
  proof_fjBot_safeD hP hp hsup hQ

/-- **It is equal to `⊥`** in the order of pools, with a part of `P`: `fork-join` with the body `⊥`. -/
theorem fjBot_equivS (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjBot P κs x)) :
    EquivSRev M sem (fun _ => ∅) D (fjBot P κs x) ⊥ p :=
  proof_fjBot_equivS hW hE hsem hP hp hsup

/-- **Two such trees with different results are equal** in the order of pools. -/
theorem fjBot_equivS_fjBot {x' : X} (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjBot P κs x))
    (hsup' : Supports (↑D : Set 𝔸) (fjBot P κs x')) :
    EquivSRev M sem (fun _ => ∅) D (fjBot P κs x) (fjBot P κs x') p :=
  (fjBot_equivS hW hE hsem hP hp hsup).trans (fjBot_equivS hW hE hsem hP hp hsup').symm

/-- **It is valid on runs** with a part of `P`, for every postcondition: it has no result. -/
theorem fjBot_validRuns (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hmono : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂)
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjBot P κs x)) :
    ValidRuns M sem Post (fun _ => ∅) D (fjBot P κs x) p :=
  LeSRev.validRuns hW (fun _ _ _ => Set.Subset.rfl) hPost (fjBot_equivS hW hE hsem hP hp hsup).1
    ((Machine.safeD_botRev Post _ D p).validRuns hmono (fun _ _ _ => Set.Subset.rfl))

/-- **It is not safe** with a part `p` of `P`, for a postcondition that does not have `x` with `p`: safety
asks the rest of the `join`, which no run passes. -/
theorem fjBot_not_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hp : p ∈ sem P) (hne : ∀ D', (x, p) ∉ Q D') :
    ¬ M.SafeDRev sem Q Sp D (fjBot P κs x) p :=
  fork_join_not_safeD hp hp fun D' hs => hne D' (hs.unfold.ret x rfl)

end Pool

end SSA
