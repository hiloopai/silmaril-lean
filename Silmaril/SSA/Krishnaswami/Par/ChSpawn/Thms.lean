module

public import Silmaril.SSA.Krishnaswami.Par.ChSpawn.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.ChSpawn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSpawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u}

attribute [local instance] instNominalPUnit

namespace Sched

variable {𝒮 : M.Sched}

/-! ## Threads beside each other -/

theorem finSupp_join2 {t₁ t₂ : Tree S.R PUnit.{u + 1}} (h₁ : Tree.FinSupp 𝔸 t₁)
    (h₂ : Tree.FinSupp 𝔸 t₂) : Tree.FinSupp 𝔸 (𝒮.join2 t₁ t₂) :=
  proof_finSupp_join2 h₁ h₂

theorem Le.join2 {t₁ t₁' t₂ t₂' : Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Le Eq t₁ t₁')
    (h₂ : 𝒮.Le Eq t₂ t₂') : 𝒮.Le Eq (𝒮.join2 t₁ t₂) (𝒮.join2 t₁' t₂') :=
  Le.proof_join2 h₁ h₂

theorem join2_assoc_le (t₁ t₂ t₃ : Tree S.R PUnit.{u + 1}) :
    𝒮.Le Eq (𝒮.join2 (𝒮.join2 t₁ t₂) t₃) (𝒮.join2 t₁ (𝒮.join2 t₂ t₃)) :=
  proof_join2_assoc_le t₁ t₂ t₃

theorem join2_assoc_ge (t₁ t₂ t₃ : Tree S.R PUnit.{u + 1}) :
    𝒮.Le Eq (𝒮.join2 t₁ (𝒮.join2 t₂ t₃)) (𝒮.join2 (𝒮.join2 t₁ t₂) t₃) :=
  proof_join2_assoc_ge t₁ t₂ t₃

theorem Reach.join2 {t₁ e₁ t₂ e₂ : Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Reach t₁ e₁)
    (h₂ : 𝒮.Reach t₂ e₂) : 𝒮.Reach (𝒮.join2 t₁ t₂) (𝒮.join2 e₁ e₂) :=
  Reach.proof_join2 h₁ h₂

theorem JForm.join2 (e₁ e₂ : Tree S.R PUnit.{u + 1}) : 𝒮.JForm e₁ e₂ (𝒮.join2 e₁ e₂) :=
  JForm.proof_join2 e₁ e₂

theorem JForm.reach {e₁ e₂ J : Tree S.R PUnit.{u + 1}} (h : 𝒮.JForm e₁ e₂ J) :
    𝒮.Reach (𝒮.join2 e₁ e₂) J :=
  JForm.proof_reach h

/-- A tree of the form of `e₁ ∥ e₂` is simulated by it. -/
theorem JForm.le {e₁ e₂ J : Tree S.R PUnit.{u + 1}} (h : 𝒮.JForm e₁ e₂ J) :
    𝒮.Le Eq J (𝒮.join2 e₁ e₂) :=
  JForm.proof_le h

theorem Reach.of_jform {e₁ e₂ J J' : Tree S.R PUnit.{u + 1}} (hr : 𝒮.Reach J J')
    (hf : 𝒮.JForm e₁ e₂ J) :
    ∃ e₁' e₂', 𝒮.Reach e₁ e₁' ∧ 𝒮.Reach e₂ e₂' ∧ 𝒮.JForm e₁' e₂' J' :=
  Reach.proof_of_jform hr hf

theorem head_join2_left {t₁ t₂ e₂ : Tree S.R PUnit.{u + 1}} {a : S.Act}
    {κ : S.R a → Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Head t₁ (Tree.node a κ))
    (h₂ : 𝒮.Reach t₂ e₂) :
    𝒮.Head (𝒮.join2 t₁ t₂) (Tree.node a fun b => 𝒮.join2 (κ b) e₂) :=
  proof_head_join2_left h₁ h₂

theorem head_join2_right {t₁ e₁ t₂ : Tree S.R PUnit.{u + 1}} {a : S.Act}
    {κ : S.R a → Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Reach t₁ e₁)
    (h₂ : 𝒮.Head t₂ (Tree.node a κ)) :
    𝒮.Head (𝒮.join2 t₁ t₂) (Tree.node a fun b => 𝒮.join2 e₁ (κ b)) :=
  proof_head_join2_right h₁ h₂

theorem reach_join2_bot_left {t₁ : Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Reach t₁ ⊥)
    (t₂ : Tree S.R PUnit.{u + 1}) : 𝒮.Reach (𝒮.join2 t₁ t₂) ⊥ :=
  proof_reach_join2_bot_left h₁ t₂

theorem reach_join2_bot_right (t₁ : Tree S.R PUnit.{u + 1}) {t₂ : Tree S.R PUnit.{u + 1}}
    (h₂ : 𝒮.Reach t₂ ⊥) : 𝒮.Reach (𝒮.join2 t₁ t₂) ⊥ :=
  proof_reach_join2_bot_right t₁ h₂

/-- The heads of `t₁ ∥ t₂`, as a thread, that are not leaves. -/
theorem Head.of_join2 {t₁ t₂ h : Tree S.R PUnit.{u + 1}} (hh : 𝒮.Head (𝒮.join2 t₁ t₂) h) :
    (∃ (a : S.Act) (κ : S.R a → Tree S.R PUnit.{u + 1}) (e₂ : Tree S.R PUnit.{u + 1}),
        𝒮.Head t₁ (Tree.node a κ) ∧ 𝒮.Reach t₂ e₂ ∧
        h = Tree.node a fun b => 𝒮.join2 (κ b) e₂) ∨
      (∃ (a : S.Act) (κ : S.R a → Tree S.R PUnit.{u + 1}) (e₁ : Tree S.R PUnit.{u + 1}),
        𝒮.Reach t₁ e₁ ∧ 𝒮.Head t₂ (Tree.node a κ) ∧
        h = Tree.node a fun b => 𝒮.join2 e₁ (κ b)) ∨
      (h = ⊥ ∧ (𝒮.Reach t₁ ⊥ ∨ 𝒮.Reach t₂ ⊥)) ∨ h = Tree.ret PUnit.unit :=
  Head.proof_of_join2 hh

/-! ## A race of two threads with a tree -/

/-- `race(t₁ ∥ t₂, d)` is simulated by `race(t₁, race(t₂, d))`. -/
theorem race_join2_le {t₁ t₂ : Tree S.R PUnit.{u + 1}} (h₁ : Tree.FinSupp 𝔸 t₁)
    (h₂ : Tree.FinSupp 𝔸 t₂) (d : Tree S.R Z) :
    𝒮.Le (fun p q => q.1.1 = p.1 ∧ 𝒮.Le Eq p.2.1 (𝒮.join2 q.2.1 q.1.2.1))
      (𝒮.race (𝒮.join2 t₁ t₂) d) (𝒮.race t₁ (𝒮.race t₂ d)) :=
  proof_race_join2_le h₁ h₂ d

/-- `race(t₁, race(t₂, d))` is simulated by `race(t₁ ∥ t₂, d)`. -/
theorem race_join2_ge {t₁ t₂ : Tree S.R PUnit.{u + 1}} (h₁ : Tree.FinSupp 𝔸 t₁)
    (h₂ : Tree.FinSupp 𝔸 t₂) (d : Tree S.R Z) :
    𝒮.Le (fun q p => q.1.1 = p.1 ∧ 𝒮.Le Eq (𝒮.join2 q.2.1 q.1.2.1) p.2.1)
      (𝒮.race t₁ (𝒮.race t₂ d)) (𝒮.race (𝒮.join2 t₁ t₂) d) :=
  proof_race_join2_ge h₁ h₂ d

theorem resLe_refl (p : X × Th 𝔸 S) : 𝒮.resLe p p := ⟨rfl, Le.refl _⟩

theorem resLe_trans {p p' p'' : X × Th 𝔸 S} (h : 𝒮.resLe p p') (h' : 𝒮.resLe p' p'') :
    𝒮.resLe p p'' :=
  ⟨h.1.trans h'.1, h.2.trans' h'.2 fun _ _ _ e e' => e.trans e'⟩

theorem RLe.refl (c : Tree S.R (X × Th 𝔸 S)) : 𝒮.RLe c c :=
  (Le.refl c).mono fun p _ e => e ▸ resLe_refl p

theorem RLe.trans {c c' c'' : Tree S.R (X × Th 𝔸 S)} (h : 𝒮.RLe c c') (h' : 𝒮.RLe c' c'') :
    𝒮.RLe c c'' := Le.trans' h h' fun _ _ _ => resLe_trans

theorem REq.refl (c : Tree S.R (X × Th 𝔸 S)) : 𝒮.REq c c := ⟨RLe.refl c, RLe.refl c⟩

theorem REq.of_eq {c c' : Tree S.R (X × Th 𝔸 S)} (h : c = c') : 𝒮.REq c c' := h ▸ REq.refl c

theorem REq.symm {c c' : Tree S.R (X × Th 𝔸 S)} (h : 𝒮.REq c c') : 𝒮.REq c' c := ⟨h.2, h.1⟩

theorem REq.trans {c c' c'' : Tree S.R (X × Th 𝔸 S)} (h : 𝒮.REq c c') (h' : 𝒮.REq c' c'') :
    𝒮.REq c c'' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- What follows a race is monotone. -/
theorem after_le {q q' : (Y × Th 𝔸 S) × Th 𝔸 S} (h₁ : 𝒮.resLe q.1 q'.1)
    (h₂ : 𝒮.Le Eq q.2.1 q'.2.1) : 𝒮.RLe (𝒮.after q) (𝒮.after q') :=
  proof_after_le h₁ h₂

/-- `;;` is monotone. -/
theorem RLe.seqS {c c' : Tree S.R (X × Th 𝔸 S)} {k k' : X → Tree S.R (Y × Th 𝔸 S)}
    (h : 𝒮.RLe c c') (hk : ∀ x, 𝒮.RLe (k x) (k' x)) : 𝒮.RLe (𝒮.seqS c k) (𝒮.seqS c' k') :=
  RLe.proof_seqS h hk

theorem REq.seqS {c c' : Tree S.R (X × Th 𝔸 S)} {k k' : X → Tree S.R (Y × Th 𝔸 S)}
    (h : 𝒮.REq c c') (hk : ∀ x, 𝒮.REq (k x) (k' x)) : 𝒮.REq (𝒮.seqS c k) (𝒮.seqS c' k') :=
  ⟨h.1.seqS fun x => (hk x).1, h.2.seqS fun x => (hk x).2⟩

/-- `lift` is monotone. -/
theorem RLe.lift {c c' : Tree S.R X} (h : 𝒮.Le Eq c c') : 𝒮.RLe (lift 𝔸 c) (lift 𝔸 c') := by
  refine Le.bind h ?_
  rintro x _ rfl
  exact Le.ret (resLe_refl _)

/-- `close` is monotone. -/
theorem RLe.close {c c' : Tree S.R (X × Th 𝔸 S)} (h : 𝒮.RLe c c') :
    𝒮.Le Eq (close c) (close c') :=
  Le.bind h fun _ _ hp => Le.bind hp.2 fun _ _ _ => Le.ret hp.1

/-- `spawn` is monotone. -/
theorem RLe.spawnR {t t' : Tree S.R PUnit.{u + 1}} (ht : Tree.FinSupp 𝔸 t)
    (ht' : Tree.FinSupp 𝔸 t') (h : 𝒮.Le Eq t t') : 𝒮.RLe (spawnR 𝔸 t) (spawnR 𝔸 t') :=
  RLe.proof_spawnR ht ht' h

section Assoc

variable (c : Tree S.R (X × Th 𝔸 S)) (k : X → Tree S.R (Y × Th 𝔸 S))
  (k' : Y → Tree S.R (Z × Th 𝔸 S))

theorem seqS_seqS_left : 𝒮.seqS (𝒮.seqS c k) k' =
    c.bind fun p => (𝒮.race p.2.1 (k p.1)).bind fun r => (𝒮.after r).bind (𝒮.thenS k') :=
  proof_seqS_seqS_left c k k'

theorem seqS_seqS_right : (𝒮.seqS c fun x => 𝒮.seqS (k x) k') =
    c.bind fun p => (𝒮.race p.2.1 (k p.1)).bind fun r =>
      (𝒮.race r.2.1 (𝒮.thenS k' r.1)).bind 𝒮.after :=
  proof_seqS_seqS_right c k k'

/-- The left side, after the first two regions: the two threads run beside each other. -/
theorem after_thenS (r : (Y × Th 𝔸 S) × Th 𝔸 S) : (𝒮.after r).bind (𝒮.thenS k') =
    (𝒮.race (𝒮.join2 r.2.1 r.1.2.1) (k' r.1.1)).bind 𝒮.after :=
  proof_after_thenS k' r

/-- The right side, after the first two regions: a race in a race. -/
theorem race_thenS (r : (Y × Th 𝔸 S) × Th 𝔸 S) :
    (𝒮.race r.2.1 (𝒮.thenS k' r.1)).bind 𝒮.after =
      (𝒮.race r.2.1 (𝒮.race r.1.2.1 (k' r.1.1))).bind fun s =>
        𝒮.after ((s.1.1.1, Tree.fs 𝔸 (𝒮.join2 s.1.2.1 s.1.1.2.1)), s.2) :=
  proof_race_thenS k' r

/-- `(c ;; k) ;; k'` is simulated by `c ;; (x ↦ k x ;; k')`. -/
theorem seqS_assoc_le :
    𝒮.RLe (𝒮.seqS (𝒮.seqS c k) k') (𝒮.seqS c fun x => 𝒮.seqS (k x) k') :=
  proof_seqS_assoc_le c k k'

/-- `c ;; (x ↦ k x ;; k')` is simulated by `(c ;; k) ;; k'`. -/
theorem seqS_assoc_ge :
    𝒮.RLe (𝒮.seqS c fun x => 𝒮.seqS (k x) k') (𝒮.seqS (𝒮.seqS c k) k') :=
  proof_seqS_assoc_ge c k k'

/-- `;;` is associative, up to the equivalence of regions. -/
theorem seqS_assoc :
    𝒮.REq (𝒮.seqS (𝒮.seqS c k) k') (𝒮.seqS c fun x => 𝒮.seqS (k x) k') :=
  ⟨seqS_assoc_le c k k', seqS_assoc_ge c k k'⟩

end Assoc

/-! ## The triples of regions -/

/-- A region that a safe region simulates is safe, for the postcondition of 10.9. -/
theorem RLe.safe [Nominal 𝔸 X] {I : Set W} {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q)
    {D : Finset 𝔸} {c c' : Tree S.R (X × Th 𝔸 S)} {h : W} (hsup : Supports (↑D : Set 𝔸) c)
    (hle : 𝒮.RLe c c') (hs : M.Safe I D c' h (spawnPost M I Q)) :
    M.Safe I D c h (spawnPost M I Q) :=
  RLe.proof_safe hQ hsup hle hs

/-- Equivalent regions have the same triples. -/
theorem REq.safe_iff [Nominal 𝔸 X] {I : Set W} {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q)
    {D : Finset 𝔸} {c c' : Tree S.R (X × Th 𝔸 S)} {h : W} (hsup : Supports (↑D : Set 𝔸) c)
    (hsup' : Supports (↑D : Set 𝔸) c') (he : 𝒮.REq c c') :
    M.Safe I D c h (spawnPost M I Q) ↔ M.Safe I D c' h (spawnPost M I Q) :=
  ⟨RLe.safe hQ hsup' he.2, RLe.safe hQ hsup he.1⟩

end Sched

end Machine

end SSA
