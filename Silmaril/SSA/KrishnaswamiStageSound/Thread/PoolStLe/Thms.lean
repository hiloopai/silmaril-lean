module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolStLe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageSound.Thread.PoolStLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStLe.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

/-- **A dead state has no thread at an action of the model**, for a pool with the invariant and
a model in which no action is blocked. -/
theorem noAct_of_dead (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hG : Sound M sem E u)
    (hd : (sys M sem E).Dead u) : u.2.1.NoAct :=
  proof_noAct_of_dead hnb hG hd

variable [MulAction (FinPerm 𝔸) E.Q]

namespace StLe

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {G G' D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q q₂ : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A state is stuck where it is. -/
theorem refl (G : Finset 𝔸) (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : StLe M sem E G u u :=
  fun q' h => ⟨1, fun _ _ => rfl, by rw [one_smul]; exact h⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Up to a renaming that fixes fewer names. -/
theorem mono (hG : G' ⊆ G) (h : StLe M sem E G u v) : StLe M sem E G' u v :=
  proof_mono hG h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Two pools of which the second is stuck where the first is. -/
theorem of_stuck (h : ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D' σ' q₂ q') :
    StLe M sem E G (D, σ, q) (D', σ', q₂) :=
  fun q' hs => ⟨1, fun _ _ => rfl, by rw [one_smul]; exact h q' hs⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The order is transitive. -/
theorem trans (h₁ : StLe M sem E G u v) (h₂ : StLe M sem E G v w) : StLe M sem E G u w :=
  proof_trans h₁ h₂

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A state that comes to a state above is above. -/
theorem of_reach {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach v v')
    (h : StLe M sem E G u v') : StLe M sem E G u v := fun q' hs => by
  obtain ⟨π, hπ, D₁, σ₁, hr₁, hne, hd⟩ := h q' hs
  exact ⟨π, hπ, D₁, σ₁, Sys.Reach.trans hr hr₁, hne, hd⟩

/-- The state above may know fewer names, if they are the names of the state. -/
theorem fewer (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : StLe M sem E G u (D, σ, q)) (hD : D' ⊆ D) (hK : Known E D' σ q) :
    StLe M sem E G u (D', σ, q) :=
  proof_fewer hW hE hsem h hD hK

/-- **A state whose names are known is below itself renamed, with other names known**, for a
renaming that fixes `G`, the names that the environment has for good: the names known are among
those of the state renamed and the names `s`, and they are the names of the state renamed. -/
theorem rename (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hK : Known E D σ q) (hG : G ⊆ D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) (s : Finset 𝔸) (hD' : D' ⊆ D.map π.toEmbedding ∪ s)
    (hK' : Known E D' (π • σ) (π • q)) :
    StLe M sem E G (D, σ, q) (D', π • σ, π • q) :=
  proof_rename hW hE hsem hN hK hG hπ s hD' hK'

/-- **A state whose names are known is below itself knowing more.** -/
theorem more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hG : G ⊆ D) (hD : D ⊆ D') : StLe M sem E G (D, σ, q) (D', σ, q) :=
  proof_more hW hE hsem hK hG hD

/-- **A pool whose thread runs first is below a state that the pools after those steps are
below**, for a pool with the invariant whose names are known, and a model in which no action is
blocked: a dead state has no thread at an action of the model, so it is in the class of what the
run after those steps shows. -/
theorem of_runsFirst (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirstNoAct M sem E s D σ q c k)
    (hK : Known E D σ q) (hS : Sound M sem E (D, σ, q)) (hG : G ⊆ D)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      StLe M sem E G (D₁, σ.setThr s (k y) p', q) v) : StLe M sem E G (D, σ, q) v :=
  proof_of_runsFirst_noAct hW hE hsem hnb h hK hS hG hle

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **Two states in a relation that the moves keep, where a step takes them to states in the
order.**  No state in the relation that has a thread is dead. -/
theorem of_lead
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Lead (sys M sem E) R Sw)
    (hnd : ∀ x v', R x v' → (sys M sem E).Reach u x → x.2.1.pool.dom ≠ ∅ →
      ¬ (sys M sem E).Dead x)
    (hSw : ∀ u₁ v₁, Sw u₁ v₁ → (sys M sem E).Reach u u₁ → (sys M sem E).Reach v v₁ →
      StLe M sem E G u₁ v₁) (hR : R u v) : StLe M sem E G u v :=
  proof_of_lead h hnd hSw hR

/-- **Two states in the order that know the same names, up to a renaming that fixes them, are
two pools of which the second is stuck where the first is**, if the names of the second are
known. -/
theorem stuck (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : StLe M sem E D (D, σ, q) (D, σ', q)) (hK : Known E D σ' q) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' := fun q' hs => by
  obtain ⟨π, hπ, h1⟩ := h q' hs
  exact StuckAt.rename hW hE hsem hK hπ h1

end StLe

end Pool

end SSA
