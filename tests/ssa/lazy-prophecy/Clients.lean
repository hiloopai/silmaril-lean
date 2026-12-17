module

import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms
import Silmaril.SSA.LazyProphecy.Thms

/-! Independent clients of Neel Krishnaswami's twelfth- and thirteenth-pass relations.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V2a3fbcd1.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

variable {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazy M sem E G hid Rs F).Q) × BkGh 𝔸}

/-- A first resumption can add waiting names. It records no bindings
when the source had neither waiting names nor past bindings. -/
theorem afterFirstMove {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    {a : (Env.lazy M sem E G hid Rs F).Q}
    (ha : (lzOf a).wait = ∅) (hb : (lzOf a).bound = [])
    (hm : (Env.lazy M sem E G hid Rs F).move a B N l acc (f 0).1.2.2)
    (htr : ∀ i, (bkSys M sem (Env.lazy M sem E G hid Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) :
    ∃ bs : List (𝔸 × 𝔸), bs.length ≤ (lzOf (f 0).1.2.2).wait.card ∧
      ∀ i, PrAt bs (lzOf (f i).1.2.2) := by
  have empty := (Env.bound_eq_of_wait_empty hm ha).trans hb
  have apart : (lzOf (f 0).1.2.2).boundApart := by simp [LzSt.boundApart, empty]
  obtain ⟨bs, _, size, hp⟩ := PrAt.of_sequence htr hout apart
  rw [empty, List.length_nil, Nat.add_zero] at size
  exact ⟨bs, size, hp⟩

open _root_.SSA.SC.Pool (LibSt)

/-- Choose the list *before* supplying the transition proofs and related
target. No prediction of the bindings is required from the caller. -/
theorem chooseBeforeTransfer {own : W → Finset 𝔸} {fz : Z → Y}
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (ha : (lzOf (f 0).1.2.2).boundApart) :
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ i, n ≤ i → (lzOf (f i).1.2.2).bound = bs) ∧
      (BackStepOk M sem E fz own G Rs bs → BackMoveOk M sem E fz own G Rs bs →
        ∀ D' σ' x', LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
          ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x' →
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x')) := by
  obtain ⟨bs, stable, _⟩ := PrAt.of_sequence htr hout ha
  refine ⟨bs, stable, ?_⟩
  intro hS hM D' σ' x' h0
  exact back_inf_of_stable hS hM htr hmk hout hsafe ha stable h0

end SSA.V2a3fbcd1.SC.Pool.Clients

namespace SSA.V35c1ddb8.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- The author's instrumented sequence projects to a sequence of non-resuming
observer moves. Apply the criterion and get the exact conservation law. -/
theorem instrumented
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) :
    ((∃ bs, ∀ i, PrAt bs (lzOf (f i).1.2.2)) ↔ (lzOf (f 0).1.2.2).boundApart) ∧
    ((lzOf (f 0).1.2.2).boundApart → ∀ i, (lzOf (f i).1.2.2).wait.card + (lzOf (f i).1.2.2).bound.length =
      (lzOf (f 0).1.2.2).wait.card + (lzOf (f 0).1.2.2).bound.length) := by
  let q := fun i => (f i).1.2.2
  have hm := fun i => bk_tr_cases (htr i) (hout i)
  exact ⟨PrAt.exists_iff (q := q) hm, fun h => (PrAt.of_moves (q := q) hm h).1⟩

end SSA.V35c1ddb8.SC.Pool.Clients
