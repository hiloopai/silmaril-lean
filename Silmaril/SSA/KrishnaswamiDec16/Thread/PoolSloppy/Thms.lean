module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St : Type*}

variable {S : Sys St} {F : St → Prop}

theorem mark_tr {s s' : St} (h : (S.mark F).tr s s') : S.Reach s s' :=
  proof_mark_tr h

theorem tr_mark {s s' : St} (h : S.tr s s') : (S.mark F).tr s s' :=
  proof_tr_mark h

/-- The finite runs are those of the system. -/
theorem mark_reach_iff {s s' : St} : (S.mark F).Reach s s' ↔ S.Reach s s' :=
  proof_mark_reach_iff

/-- An infinite run of the system is one with its steps as moves. -/
theorem Inf.mark {s : St} (h : S.Inf s) : (S.mark F).Inf s :=
  Inf.proof_mark h

/-- If no step is marked, the infinite runs are those of the system. -/
theorem inf_of_mark_false {s : St} (h : (S.mark fun _ => False).Inf s) : S.Inf s :=
  proof_inf_of_mark_false h

/-- A divergence at a state of `F`, which the steps keep, is an infinite run. -/
theorem Div.mark_inf (hF : ∀ s s', F s → S.step s s' → F s') {s : St} (hs : F s)
    (h : S.Div s) : (S.mark F).Inf s :=
  Div.proof_mark_inf hF hs h

/-- An infinite run of a system with no step starts with a move. -/
theorem Inf.first {s : St} (hstep : ∀ s s', ¬ S.step s s') (h : S.Inf s) :
    ∃ acc s', S.move s acc s' ∧ S.Inf s' :=
  Inf.proof_first hstep h

/-- From a state of `F` with an infinite run, the system comes to a marked move with an infinite
run after it, or diverges.  The steps and the moves keep `F`, and a move from a state of `F` may be
marked: the marked move is to a state in `Up` with the state of the move, and `Up` keeps the
infinite runs. -/
theorem mark_inf_step (hF : ∀ s s', F s → S.tr s s' → F s') {Up : St → St → Prop}
    (hmv : ∀ s acc s', F s → S.move s acc s' → ∃ s'', S.move s true s'' ∧ Up s' s'')
    (hUp : ∀ s s', Up s s' → (S.mark F).Inf s → (S.mark F).Inf s') {y : St} (hy : F y)
    (h : (S.mark F).Inf y) :
    (∃ z z', S.Reach y z ∧ S.move z true z' ∧ (S.mark F).Inf z') ∨ S.Div y :=
  proof_mark_inf_step hF hmv hUp hy h

/-- **The cases of an infinite run with the steps as moves.**  It is an infinite run of the system,
or it comes to a state of `F` at which the system diverges. -/
theorem mark_inf_cases (hF : ∀ s s', F s → S.tr s s' → F s') {Up : St → St → Prop}
    (hmv : ∀ s acc s', F s → S.move s acc s' → ∃ s'', S.move s true s'' ∧ Up s' s'')
    (hUp : ∀ s s', Up s s' → (S.mark F).Inf s → (S.mark F).Inf s') {s : St}
    (h : (S.mark F).Inf s) : S.Inf s ∨ ∃ w, S.Reach s w ∧ F w ∧ S.Div w :=
  proof_mark_inf_cases hF hmv hUp h

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem NSet.smul_val (π : FinPerm 𝔸) (s : NSet 𝔸) : (π • s).val = s.val.map π.toEmbedding :=
  NSet.proof_smul_val π s

/-- A support of a finite set of names has its names. -/
theorem NSet.subset_of_supports {x : NSet 𝔸} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) x) : x.val ⊆ s :=
  NSet.proof_subset_of_supports h

namespace KMap

variable {K : KMap 𝔸} {t s : 𝔸} {B : Finset 𝔸}

omit [Infinite 𝔸] in
theorem get_add_self (K : KMap 𝔸) (t : 𝔸) (B : Finset 𝔸) : (K.add t B).get t = K.get t ∪ B :=
  proof_get_add_self K t B

omit [Infinite 𝔸] in
theorem get_add_of_ne (K : KMap 𝔸) (h : s ≠ t) (B : Finset 𝔸) : (K.add t B).get s = K.get s :=
  proof_get_add_of_ne K h B

omit [Infinite 𝔸] in
theorem get_subset_add (K : KMap 𝔸) (s t : 𝔸) (B : Finset 𝔸) : K.get s ⊆ (K.add t B).get s :=
  proof_get_subset_add K s t B

omit [Infinite 𝔸] in
theorem smul_get (π : FinPerm 𝔸) (K : KMap 𝔸) (t : 𝔸) :
    (π • K).get (π t) = (K.get t).map π.toEmbedding := by
  rw [get, get, FMap.smul_val_apply]
  cases K.val t <;> rfl

omit [Infinite 𝔸] in
theorem smul_add (π : FinPerm 𝔸) (K : KMap 𝔸) (t : 𝔸) (B : Finset 𝔸) :
    π • K.add t B = (π • K).add (π t) (B.map π.toEmbedding) := by
  rw [add, add, FMap.smul_insert, smul_get, ← Finset.map_union]
  rfl

/-- A support of the map has the names of each thread. -/
theorem get_subset {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) K) (t : 𝔸) : K.get t ⊆ D :=
  proof_get_subset h t

/-- A thread whose id is not in a support of the map has no names. -/
theorem get_eq_empty {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) K) (ht : t ∉ D) : K.get t = ∅ := by
  rw [get, FMap.not_mem_dom_iff.1 fun hm => ht (FMap.dom_subset_of_supports h hm)]

omit [Infinite 𝔸] in
theorem add_mono {K K' : KMap 𝔸} (h : K.get s ⊆ K'.get s) (t : 𝔸) (B : Finset 𝔸) :
    (K.add t B).get s ⊆ (K'.add t B).get s :=
  proof_add_mono h t B

theorem supports_add {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) K) (ht : t ∈ D) (hB : B ⊆ D) :
    Supports (↑D : Set 𝔸) (K.add t B) :=
  proof_supports_add h ht hB

end KMap

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

variable {M sem}

theorem Chain.trans {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {Ks : Finset 𝔸} {p : Part 𝔸 W Fml}
    {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} (h : Chain M sem Sp Ks p c c')
    (h' : Chain M sem Sp Ks p c' c'') : Chain M sem Sp Ks p c c'' := by
  induction h with
  | refl => exact h'
  | cons hl ht hs _ ih => exact Chain.cons hl ht hs (ih h')

theorem Chain.mono {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {Ks Ks' : Finset 𝔸} {p : Part 𝔸 W Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (h : Chain M sem Sp Ks p c c') (hK : Ks ⊆ Ks') :
    Chain M sem Sp Ks' p c c' := by
  induction h with
  | refl => exact Chain.refl _
  | cons hl ht hs _ ih => exact Chain.cons hl ht (hs.mono (Finset.coe_subset.2 hK)) ih

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread may stop, by its run token, with a part of its postcondition at `stop`. -/
theorem stopOk_stopPost (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    StopOk sem (σ.stopPost sem t) (σ.tok.val t) :=
  proof_stopOk_stopPost σ t

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem BudStep.congr {cost cost' : Prop} {b b' : Option ℕ} (h : cost ↔ cost')
    (hb : BudStep cost b b') : BudStep cost' b b' :=
  BudStep.proof_congr h hb

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A step that does not cost keeps the budget. -/
theorem BudStep.eq_of_not {cost : Prop} {b b' : Option ℕ} (hc : ¬ cost)
    (hb : BudStep cost b b') : b' = b :=
  BudStep.proof_eq_of_not hc hb

section Ghost

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem ghost_smul (π : FinPerm 𝔸) (x : E.ghost.Q) : π • x = (x.1, π • x.2.1, π • x.2.2) :=
  proof_ghost_smul π x

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem ghost_supports_iff {s : Set 𝔸} {x : E.ghost.Q} :
    Supports s x ↔ Supports s x.2.1 ∧ Supports s x.2.2 :=
  proof_ghost_supports_iff

/-- **`E.ghost` has names**, if `E` has. -/
theorem Env.Named.ghost {G : Finset 𝔸} (hN : E.Named G) : E.ghost.Named G :=
  Env.Named.proof_ghost hN

end Ghost

/-- **A run of the pool is a run of the pool with exchanges**, with no exchange and the budget
unbounded.  The steps of the pool are moves, marked at the states of `E` in `F`. -/
theorem mark_le_gsys (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    Sys.Sim ((sys M sem E).mark fun u => F u.2.2) (gsys M sem E F)
      (fun u v => v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = none ∧ v.2.2.2.2 = u.2.2) :=
  proof_mark_le_gsys E F

section Inv

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-- An exchange keeps the names known and the pool good. -/
theorem Exch.inv {D : Finset 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} {x : E.ghost.Q} {t : 𝔸}
    (hx : Exch M sem x.2.1 t σ σ₀) (hI : GInv M sem E (D, σ, x)) : GInv M sem E (D, σ₀, x) :=
  Exch.proof_inv hx hI

/-- **A move of the pool with exchanges keeps the names known and the pool good.** -/
theorem GInv.move (hW : NomSepAlg.W1 𝔸 W) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    {acc : Bool} (hI : GInv M sem E u) (h : (gsys M sem E F).move u acc u') :
    GInv M sem E u' :=
  GInv.proof_move hW hI h

end Inv

end Pool

end SSA
