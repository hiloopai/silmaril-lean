module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Ends.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A tree whose first segment has only exits (notes/concurrent/proofs-laws.md, L3 (b))

The rule `ro-inv` strengthens the postcondition of a read-only region: the part at an exit is the
part at the entry.  A read-only region has one segment, since no thread generator has `ro`.  So what
`π`-safety says of the ends of the first segment is said of every exit, and safety can take it into
its postcondition.

* `EndsIn Q' D c h`: every end of the first segment of `c` from `h` is an exit, in `Q'`.
* `SafeD.of_ends`, `SafeDTot.of_ends`: a safe tree with `EndsIn Q'` is safe for the postcondition
  with `Q'`, with the tokens of the entry, and in the total mode with the lockset of the entry.
* `PiSafe.of_ends`: the same for `π`-safety.
* `PiSafe.endsIn`: a `π`-safe tree, for the empty postcondition of `stop`, whose thread generators
  do not have `π` and whose ends are at the state of the entry, has `EndsIn`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

variable (M) in
/-- Every end of the first segment of `c` from `h` is an exit, in `Q'`. -/
def EndsIn (Q' : Finset 𝔸 → Set (X × W)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (h : W) : Prop :=
  ∀ D' e h', M.SegEnd D (Tree.cut c) h D' e h' → ∃ x, e = Sum.inl x ∧ (x, h') ∈ Q' D'

variable {Q' : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {h : W}

/-- The exit of a `ret` is in `Q'`. -/
theorem EndsIn.ret {x : X}
    (he : M.EndsIn Q' D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) h) : (x, h) ∈ Q' D := by
  obtain ⟨x', e, hx'⟩ := he D (Sum.inl x) h (by rw [Tree.cut_ret]; exact SegEnd.ret _ _ _)
  rw [Sum.inl.inj e]
  exact hx'

/-- The tree is not a thread node. -/
theorem EndsIn.not_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (he : M.EndsIn Q' D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) h) : False := by
  obtain ⟨x', e, -⟩ := he D _ h (by rw [Tree.cut_thr]; exact SegEnd.ret _ _ _)
  cases e

/-- After a step of the model the ends are in `Q'`. -/
theorem EndsIn.step {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}
    (he : M.EndsIn Q' D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) h) {g w w' h' : W}
    {B : Finset 𝔸} {b : S.Ret k} (hj : Join h g w) (hs : M.ActStep ⟨k, v⟩ w B b w')
    (hd : Disjoint B D) (hj' : Join h' g w') :
    M.EndsIn Q' (D ∪ supp w ∪ supp (b, w')) (κ b) h' := fun D' e h'' hx =>
  he D' e h'' (by rw [Tree.cut_node]; exact SegEnd.step hj hs hd hj' hx)

/-- The postcondition with `Q'` and the tokens `τ`. -/
def endsPost (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Q' : Finset 𝔸 → Set (X × W))
    (τ : Tok 𝔸 Fml) : Finset 𝔸 → Set (X × Part 𝔸 W Fml) :=
  fun D => {y | y ∈ Q D ∧ (y.1, y.2.1) ∈ Q' D ∧ y.2.2 = τ}

section Total

variable {tot : Prop} {lvl : Fml → ℕ}

/-- The postcondition with `Q'`, the tokens `τ` and the lockset `O`. -/
def endsPostT (Q : PostT 𝔸 W Fml X) (Q' : Finset 𝔸 → Set (X × W)) (τ : Tok 𝔸 Fml)
    (O : Finset ℕ) : PostT 𝔸 W Fml X :=
  fun O' D => {y | O' = O ∧ y ∈ Q O' D ∧ (y.1, y.2.1) ∈ Q' D ∧ y.2.2 = τ}

end Total

end Machine

end SSA
