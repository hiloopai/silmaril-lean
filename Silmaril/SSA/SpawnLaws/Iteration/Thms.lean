module

public import Silmaril.SSA.SpawnLaws.Iteration.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Dagger
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Regions
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Choice
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Shared
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Terms

/-! # Iteration, equations and shared resources for Neel Krishnaswami’s spawn layer -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

variable {s : M.Sched}

/-- Simulation up to choices lifts from related bodies to their least iterations.
The back-edge relation may differ from the exit relation. -/
theorem le_dagger {ρ : X → X' → Prop} {σ : Y → Y' → Prop}
    {f : X → Tree S.R (Y ⊕ X)} {g : X' → Tree S.R (Y' ⊕ X')}
    (body : ∀ x x', ρ x x' → s.Le (Sum.LiftRel σ ρ) (f x) (g x')) {x x'} (rel : ρ x x') :
    s.Le σ (Tree.dagger f x) (Tree.dagger g x') :=
  Proofs.le_dagger body rel

/-- Iteration respects the residual-thread order, including at entry. -/
theorem rle_iterS {c d : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)} {p q : X × Th 𝔸 S}
    (body : ∀ x, s.RLe (c x) (d x)) (start : s.resLe p q) :
    s.RLe (s.iterS c p) (s.iterS d q) :=
  Proofs.rle_iterS body start

theorem req_iterS {c d : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)}
    (body : ∀ x, s.REq (c x) (d x)) (p : X × Th 𝔸 S) :
    s.REq (s.iterS c p) (s.iterS d p) :=
  ⟨rle_iterS (fun x => (body x).1) (Sched.resLe_refl p),
    rle_iterS (fun x => (body x).2) (Sched.resLe_refl p)⟩

/-- Joining parallel results preserves the residual-thread order. -/
theorem rle_joinP {a a' : Tree S.R (X × Th 𝔸 S)} {b b' : Tree S.R (Y × Th 𝔸 S)}
    (ha : s.RLe a a') (hb : s.RLe b b') : s.RLe (s.joinP a b) (s.joinP a' b') :=
  Proofs.rle_joinP ha hb

variable (s) in
/-- Two-way simulation need not preserve possible divergence. -/
theorem choice_divergence (w : W) :
    s.Le Eq (chooseAgain s) (chooseOnce s) ∧ s.Le Eq (chooseOnce s) (chooseAgain s) ∧
      M.Diverges (chooseAgain s) w ∧ ¬ M.Diverges (chooseOnce s) w :=
  Proofs.choice_divergence s w

open SepAlg

variable [Nominal 𝔸 X] {J : Set W} {D : Finset 𝔸} {h : W}
  {Q Q' : Finset 𝔸 → Set (X × W)}

/-- Every singleton shared resource is precise, even when it is nonempty. -/
theorem precise_singleton {V : Type*} [SepAlg V] (v : V) : Precise {v} :=
  fun _ _ _ _ _ ha hb _ _ => ha.trans hb.symm

/-- Precision makes the two private successor parts coincide. -/
theorem safe_and {c : Tree S.R X} (precise : Precise J) (s₁ : M.Safe J D c h Q)
    (s₂ : M.Safe J D c h Q') : M.Safe J D c h (fun d => Q d ∩ Q' d) :=
  Proofs.safe_and precise s₁ s₂

/-- A joined region keeping its private part can give it back to the main result. -/
theorem shared_roInv {c : Tree S.R (X × Th 𝔸 S)} (precise : Precise J) (joined : Sched.Joined c)
    (safe : M.Safe J D c h (spawnPost M J Q)) (keeps : M.Safe J D c h (keepPost h)) :
    M.Safe J D c h (spawnPost M J fun d => {p | p ∈ Q d ∧ p.2 = h}) :=
  Proofs.shared_roInv precise joined safe keeps

/-- Treat a shared part as a frame throughout an unshared run. -/
theorem safe_share {c : Tree S.R X} (safe : M.Safe {emp} D c h Q) : M.Safe J D c h Q :=
  Proofs.safe_share safe

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg
attribute [local instance] Machine.instNominalPUnit
variable {L : LTyR I Γ l} {Iₛ : Set W}

theorem below_refl (r : STm I Γ l) : Below r r := fun _ => Machine.Sched.RLe.refl _

theorem below_trans {r s t : STm I Γ l} (hr : Below r s) (hs : Below s t) : Below r t :=
  fun γ => (hr γ).trans (hs γ)

theorem below_lift {r s : RTm I Γ l .reg} (h : ∀ γ, I.sch.Le Eq (r.den γ) (s.den γ)) :
    Below (.lift r) (.lift s) :=
  fun γ => Machine.Sched.RLe.lift (h γ)

theorem below_seq {A : S.Ty} {a a' : STm I Γ (.arr A)} {b b' : STm I (A :: Γ) l}
    (ha : Below a a') (hb : Below b b') : Below (.seq a b) (.seq a' b') :=
  fun γ => (ha γ).seqS fun x => hb (γ, x)

theorem below_par {A B : S.Ty} {a a' : STm I Γ (.arr A)} {b b' : STm I Γ (.arr B)}
    {k k' : STm I (B :: A :: Γ) l} (ha : Below a a') (hb : Below b b') (hk : Below k k') :
    Below (.par a b k) (.par a' b' k') :=
  fun γ => (rle_joinP (ha γ) (hb γ)).seqS fun p => hk ((γ, p.1), p.2)

theorem below_iter {A : S.Ty} (v : Tm S .pure Γ A) {a b : STm I (A :: Γ) (.prod l (.arr A))}
    (ha : Below a b) : Below (.iter v a) (.iter v b) :=
  fun γ => rle_iterS (fun x => ha (γ, x)) (Machine.Sched.resLe_refl _)

theorem shared_emp (r : STm I Γ l) (P : Assn I Γ) : Shared {emp} L r P ↔ ValidS L r P :=
  Iff.rfl

/-- Contextual replacement in a spawned child and its main region. -/
theorem below_spawn {e e' : STm I Γ (.arr .unit)} {r r' : STm I Γ l}
    (he : Below e e') (hr : Below r r') : Below (.spawn e r) (.spawn e' r') :=
  Proofs.below_spawn he hr

/-- Contextual replacement in a branch. -/
theorem below_case {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    {a a' : STm I (A :: Γ) l} {b b' : STm I (B :: Γ) l}
    (ha : Below a a') (hb : Below b b') : Below (.case v a b) (.case v a' b') :=
  Proofs.below_case v ha hb

/-- Refinement preserves safety with the same shared invariant. -/
theorem below_safe {r s : STm I Γ l} {P : Assn I Γ} (hr : Below r s)
    (safe : Shared Iₛ L s P) : Shared Iₛ L r P :=
  Proofs.below_safe hr safe

/-- An original triple holds when arbitrary resources are shared. -/
theorem share {r : STm I Γ l} {P : Assn I Γ} (safe : ValidS L r P) : Shared Iₛ L r P :=
  Proofs.share safe

/-- A child returns the empty part. -/
theorem shared_spawn {P F : Assn I Γ} {φ : Fx} {e : STm I Γ (.arr .unit)} {s : STm I Γ l}
    (he : Shared Iₛ (.arr .unit .emp φ) e P) (hs : Shared Iₛ L s F) :
    Shared Iₛ L (.spawn e s) (P.star F) :=
  Proofs.shared_spawn he hs

/-- Retain running children through substitution. -/
theorem shared_seq {A : S.Ty} {Q : Assn I (A :: Γ)} {P : Assn I Γ} {φ : Fx}
    {s₁ : STm I Γ (.arr A)}
    {s₂ : STm I (A :: Γ) l} (h₁ : Shared Iₛ (.arr A Q φ) s₁ P) (h₂ : Shared Iₛ L.wk s₂ Q) :
    Shared Iₛ L (.seq s₁ s₂) P :=
  Proofs.shared_seq h₁ h₂

/-- Join the private results in a common invariant. -/
theorem shared_par {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {s₁ : STm I Γ (.arr A)} {s₂ : STm I Γ (.arr B)}
    {s : STm I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} (h₁ : Shared Iₛ (.arr A Q₁ φ₁) s₁ P₁)
    (h₂ : Shared Iₛ (.arr B Q₂ φ₂) s₂ P₂)
    (h : Shared Iₛ L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    Shared Iₛ L (.par s₁ s₂ s) ((P₁.star P₂).star F) :=
  Proofs.shared_par h₁ h₂ h

/-- Branch on an environment value. -/
theorem shared_case {A B : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ (.sum A B)}
    {s₁ : STm I (A :: Γ) l} {s₂ : STm I (B :: Γ) l}
    (h₁ : Shared Iₛ L.wk s₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : Shared Iₛ L.wk s₂ (P.wk.and (Assn.inrTop v))) : Shared Iₛ L (.case v s₁ s₂) P :=
  Proofs.shared_case h₁ h₂

/-- Carry live children across the back edge. -/
theorem shared_iter {A : S.Ty} {J : Assn I (A :: Γ)} {φ : Fx} {v : Tm S .pure Γ A}
    {s : STm I (A :: Γ) (.prod l (.arr A))}
    (h : Shared Iₛ (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J) :
    Shared Iₛ L (.iter v s) (J.subst v) :=
  Proofs.shared_iter h

/-- The two directions of a spawn equation transport all shared judgements. -/
theorem equivalent_safe {r s : STm I Γ l} {P : Assn I Γ} (h : Equivalent r s) :
    Shared Iₛ L r P ↔ Shared Iₛ L s P :=
  ⟨below_safe h.2, below_safe h.1⟩

end Silmaril.SSA.SpawnLaws
