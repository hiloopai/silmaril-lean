module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.Obs.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.Thread.Obs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Obs.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section LParts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

namespace NoLockset

variable {A B : Set (LPart 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- It is the same with "if and only if": a token is itself with some lockset. -/
theorem iff (h : NoLockset A) (p : Part 𝔸 W Fml) (o : Obs) (O : Finset ℕ) :
    ((p, o.set O) : LPart 𝔸 W Fml) ∈ A ↔ ((p, o) : LPart 𝔸 W Fml) ∈ A :=
  proof_iff h p o O

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem univ : NoLockset (Set.univ : Set (LPart 𝔸 W Fml)) := fun _ _ _ => trivial

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem empty : NoLockset (∅ : Set (LPart 𝔸 W Fml)) := fun _ _ h => h.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem inter (hA : NoLockset A) (hB : NoLockset B) : NoLockset (A ∩ B) :=
  fun q O h => ⟨hA q O h.1, hB q O h.2⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem union (hA : NoLockset A) (hB : NoLockset B) : NoLockset (A ∪ B) :=
  fun q O h => h.imp (hA q O) (hB q O)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The complement, by the form with "if and only if". -/
theorem compl (hA : NoLockset A) : NoLockset Aᶜ :=
  fun q O h h' => h ((hA.iff q.1 q.2 O).1 h')

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The implication: both sides are asked, the left one for the form with "if and only if". -/
theorem imp (hA : NoLockset A) (hB : NoLockset B) :
    NoLockset {q : LPart 𝔸 W Fml | q ∈ A → q ∈ B} :=
  fun q O h h' => hB q O (h ((hA.iff q.1 q.2 O).1 h'))

/-- The product: one of the two tokens is `none`, and the lockset is put in both. -/
theorem star (hA : NoLockset A) (hB : NoLockset B) : NoLockset (SepAlg.star A B) :=
  fun _ O ⟨p, f, hp, hf, hj⟩ =>
    ⟨(p.1, p.2.set O), (f.1, f.2.set O), hA p O hp, hB f O hf, hj.1, Obs.join_set hj.2 O⟩

/-- The magic wand has it if its right side has; the left side need not.  If the part has a
token, the argument has none, and it joins the part with the token as it was. -/
theorem wand (hB : NoLockset B) :
    NoLockset {q : LPart 𝔸 W Fml | ∀ f ∈ A, ∀ w, Join q f w → w ∈ B} :=
  proof_wand hB

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A set of parts with no obligation token does not read the lockset. -/
theorem of_none (h : ∀ q ∈ A, q.2 = Obs.none) : NoLockset A :=
  proof_of_none h

omit [NomSepAlg 𝔸 W] in
theorem liftS (P : Set W) : NoLockset (liftS P : Set (LPart 𝔸 W Fml)) :=
  of_none fun _ h => h.2.2

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem liftP (P : Set (Part 𝔸 W Fml)) : NoLockset (liftP P) := of_none fun _ h => h.2

end NoLockset

/-- `obs(m, O)` reads the lockset: it has the token at `O` and not at another lockset. -/
theorem not_noLockset_obsL (m : WithTop ℕ) {O O' : Finset ℕ} (hO : O ≠ O') :
    ¬ NoLockset (obsL 𝔸 W Fml m O) := fun h => by
  have h1 : ((emp, Obs.obs m O) : LPart 𝔸 W Fml) ∈ obsL 𝔸 W Fml m O := ⟨rfl, rfl⟩
  exact hO (Obs.obs.inj (h _ O' h1).2).2.symm

end LParts

end SSA
