module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnion.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## Two readings of a pool -/

section Sides

variable {σ σ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml X}

/-- A thread of a pool is on the left in one of two readings whose right sides share no id. -/
theorem Split.left_or_left (hA : Split σ σ₁ σ₂) (hB : Split σ τ₁ τ₂)
    (hd : Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom)) {s : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml} (hs : σ.pool.val s = some e) :
    σ₁.pool.val s = some e ∨ τ₁.pool.val s = some e :=
  Split.proof_left_or_left hA hB hd hs

/-- A result of a pool is on the left in one of two readings whose right sides share no id. -/
theorem Split.left_or_left_out (hA : Split σ σ₁ σ₂) (hB : Split σ τ₁ τ₂)
    (hd : Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom)) {s : 𝔸}
    {e : X × Part 𝔸 W Fml} (hs : σ.out.val s = some e) :
    σ₁.out.val s = some e ∨ τ₁.out.val s = some e :=
  Split.proof_left_or_left_out hA hB hd hs

end Sides

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Union

variable {E : Env 𝔸 W Fml X}

/-- A thread that is on the right in one reading is on the left in the other.  If that one is in
order, the thread at an action does not fault from its part alone, and the names known support
its tree. -/
theorem right_thread {D : Finset 𝔸} {σ σ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml X} {g₂ : Part 𝔸 W Fml}
    {q : E.Q} (hA : Split σ σ₁ σ₂) (hB : Split σ τ₁ τ₂)
    (hd : Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom))
    (hok : Ok M sem (E.beside M sem fun _ => False) (D, τ₁, (τ₂, g₂, q))) {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs : σ₂.pool.val s = some (c, p)) :
    (∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c :=
  proof_right_thread hA hB hd hok hs

variable {PA PB : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- A state with two readings that are in order is in order: a thread is on the left in one of
the two, with its part and its run token. -/
theorem Both.ok (hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v)
    (hPB : ∀ v, PB v → Ok M sem (E.beside M sem fun _ => False) v)
    (h : Both M sem E PA PB u) : Ok M sem E u :=
  Both.proof_ok hPA hPB h

/-- **A transition of the pool beside `E` keeps the two readings.**  It is a transition of each
(`split_step`, `split_move`).  A thread that steps on the right in one reading is on the left in the
other, which is in order.  A new id is on the right in one reading at most: the thread that
steps is on the left in the other, and there the right side is as it was. -/
theorem Both.tr (hW : NomSepAlg.W1 𝔸 W)
    (hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v)
    (hPB : ∀ v, PB v → Ok M sem (E.beside M sem fun _ => False) v)
    (h : Both M sem E PA PB u) (ht : (sys M sem E).tr u u') : Both M sem E PA PB u' :=
  Both.proof_tr hW hPA hPB h ht

/-- Each state that the pool beside `E` reaches has the two readings. -/
theorem Both.reach (hW : NomSepAlg.W1 𝔸 W)
    (hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v)
    (hPB : ∀ v, PB v → Ok M sem (E.beside M sem fun _ => False) v)
    (h : Both M sem E PA PB u) (hr : (sys M sem E).Reach u u') : Both M sem E PA PB u' := by
  induction hr with
  | refl => exact h
  | tail _ ht ih => exact ih.tr hW hPA hPB ht

/-- **(union).**  A pool with two readings, neither of which comes to a fault on its runs, comes to
no fault on its runs: it has the invariant of the simulations. -/
theorem Both.sound (hW : NomSepAlg.W1 𝔸 W)
    (hPA : ∀ v, PA v → Ok M sem (E.beside M sem fun _ => False) v)
    (hPB : ∀ v, PB v → Ok M sem (E.beside M sem fun _ => False) v)
    (h : Both M sem E PA PB u) : Sound M sem E u :=
  fun _ hr => (h.reach hW hPA hPB hr).ok hPA hPB

/-! ## The ids of the pool beside -/

omit [Nominal 𝔸 X] in
/-- A transition beside `E` with a pool: the names known grow, and an id that the pool gets is a
name that was not known, and is known after. -/
theorem beside_ids_tr {F : E.Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : (sys M sem (E.beside M sem F)).tr v v') :
    v.1 ⊆ v'.1 ∧ ∀ x ∈ v'.2.2.1.pool.dom ∪ v'.2.2.1.out.dom,
      x ∈ v.2.2.1.pool.dom ∪ v.2.2.1.out.dom ∨ (x ∉ v.1 ∧ x ∈ v'.1) :=
  proof_beside_ids_tr h

omit [Nominal 𝔸 X] in
/-- **Along a run beside `E` with a pool**, whose ids are names known at the start: the names known
grow and have its ids, and an id of it that was a name known at the start was an id of it at
the start.  So a thread of the pool on the left, whose id is known at the start, is no thread of
the pool beside, at any state of the run. -/
theorem beside_ids_reach {F : E.Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : (sys M sem (E.beside M sem F)).Reach v v')
    (hids : v.2.2.1.pool.dom ∪ v.2.2.1.out.dom ⊆ v.1) :
    v.1 ⊆ v'.1 ∧ v'.2.2.1.pool.dom ∪ v'.2.2.1.out.dom ⊆ v'.1 ∧
      ∀ x ∈ v'.2.2.1.pool.dom ∪ v'.2.2.1.out.dom, x ∈ v.1 →
        x ∈ v.2.2.1.pool.dom ∪ v.2.2.1.out.dom :=
  proof_beside_ids_reach h hids

end Union

/-! ## One thread of a pool, beside the others -/

section Two

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- **A pool read as one of its threads beside `E` with the others.**  If the pool fits and its names
are known, the reading is a start of the pool of that thread (`Start`), which fits: what the order
and validity on runs ask of a start. -/
theorem Known.split_at (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ g₁, JRel sem E (D, σ, q) (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) ∧
      Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t)
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) ∧
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) g₁ :=
  Known.proof_split_at hW hM hE hI hsem hK hfit ht

variable {PA PB : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop}
  {t₁ t₂ : 𝔸} {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}

/-- **A pool of two threads, with no result**, has the two readings: each thread beside `E` with the
other.  What is asked along the runs of each is asked from a start of the pool of one thread,
which fits. -/
theorem both_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅)
    (hA : ∀ g₁, Start (E.beside M sem fun _ => False) D σ.toTbl t₁ p₁ (σ.tok.val t₁)
        (((σ.dropThr t₁).dropTok t₁).withTbl Tbl.nil, g₁, q) →
      Fits sem (Cfg.one σ.toTbl t₁ c₁ p₁ (σ.tok.val t₁)) g₁ →
      (sys M sem (E.beside M sem fun _ => False)).Always PA
        (D, Cfg.one σ.toTbl t₁ c₁ p₁ (σ.tok.val t₁),
          (((σ.dropThr t₁).dropTok t₁).withTbl Tbl.nil, g₁, q)))
    (hB : ∀ g₂, Start (E.beside M sem fun _ => False) D σ.toTbl t₂ p₂ (σ.tok.val t₂)
        (((σ.dropThr t₂).dropTok t₂).withTbl Tbl.nil, g₂, q) →
      Fits sem (Cfg.one σ.toTbl t₂ c₂ p₂ (σ.tok.val t₂)) g₂ →
      (sys M sem (E.beside M sem fun _ => False)).Always PB
        (D, Cfg.one σ.toTbl t₂ c₂ p₂ (σ.tok.val t₂),
          (((σ.dropThr t₂).dropTok t₂).withTbl Tbl.nil, g₂, q))) :
    Both M sem E PA PB (D, σ, q) :=
  proof_both_two hW hM hE hI hsem hK hfit ht₁ ht₂ hdom hout hA hB

/-- **(union), for two threads.**  A pool of two threads with no result, each of which comes to no
fault beside `E` with the other, comes to no fault beside `E`. -/
theorem sound_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅)
    (hA : ∀ g₁, Start (E.beside M sem fun _ => False) D σ.toTbl t₁ p₁ (σ.tok.val t₁)
        (((σ.dropThr t₁).dropTok t₁).withTbl Tbl.nil, g₁, q) →
      Fits sem (Cfg.one σ.toTbl t₁ c₁ p₁ (σ.tok.val t₁)) g₁ →
      Sound M sem (E.beside M sem fun _ => False)
        (D, Cfg.one σ.toTbl t₁ c₁ p₁ (σ.tok.val t₁),
          (((σ.dropThr t₁).dropTok t₁).withTbl Tbl.nil, g₁, q)))
    (hB : ∀ g₂, Start (E.beside M sem fun _ => False) D σ.toTbl t₂ p₂ (σ.tok.val t₂)
        (((σ.dropThr t₂).dropTok t₂).withTbl Tbl.nil, g₂, q) →
      Fits sem (Cfg.one σ.toTbl t₂ c₂ p₂ (σ.tok.val t₂)) g₂ →
      Sound M sem (E.beside M sem fun _ => False)
        (D, Cfg.one σ.toTbl t₂ c₂ p₂ (σ.tok.val t₂),
          (((σ.dropThr t₂).dropTok t₂).withTbl Tbl.nil, g₂, q))) :
    Sound M sem E (D, σ, q) :=
  (both_two (PA := Ok M sem (E.beside M sem fun _ => False))
    (PB := Ok M sem (E.beside M sem fun _ => False)) hW hM hE hI hsem hK hfit ht₁ ht₂ hdom
    hout hA hB).sound hW (fun _ h => h) (fun _ h => h)

end Two

end Pool

end SSA
