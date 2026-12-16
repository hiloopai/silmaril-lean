module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolBeside.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolBeside

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolBeside.lean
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
/-- The ids of the pool after a step are those before, and a name that the step makes: the id of
a child. -/
theorem BStep.ids_new {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B :=
  BStep.proof_ids_new h

/-! ## The two simulations -/

section Sims

variable {E : Env 𝔸 W Fml X}

/-- **(P2), one step, apart.**  A step of the thread `s` of `σ` beside `E` is a step of `σ₁` beside `E` with `σ₂`,
if `s` is a thread of `σ₁`, and a move, if `s` is a thread of `σ₂`.  The names known are the same.  Of
a thread of `σ₂` it is asked that at an action it does not fault from its part alone, and that the
names known support its tree; nothing is asked of the state after.  If `s` is a thread of `σ₁`, the
pool `σ₂` is as it was; and a new id of `σ₂` is a name that the step makes. -/
theorem split_step (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g₁ z : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {B N : Finset 𝔸}
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hthr : ∀ c p, σ₂.pool.val s = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c) :
    ∃ σ₁' σ₂' g₁',
      (W3 M sem E).joined.step (D, σ₁, (σ₂, g₁, q)) (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q) (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      (s ∈ σ₁.pool.dom → σ₂' = σ₂) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B :=
  proof_split_step hW hsp hside hids hF hs hd hthr

omit [Nominal 𝔸 X] in
/-- **(P2), one move, apart.**  A move of `E` beside `σ` is a move of `E` with `σ₂`, beside `σ₁`.  The names
known are the same, and `σ₂` gets no id. -/
theorem split_move {D : Finset 𝔸} {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ z : Part 𝔸 W Fml}
    {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' σ₂' g₁',
      (W3 M sem E).joined.move (D, σ₁, (σ₂, g₁, q)) acc
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q') (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom :=
  proof_split_move hsp hside hids hF hmE hmv hfit' hd

/-- **(P2), apart.**  A pool `σ` beside `E`, none of whose runs comes to a fault, is simulated by `σ₁`
beside `E` with `σ₂`: a step of a thread of `σ₁` is its step, a step of a thread of `σ₂` is a move, and
a move of `E` is a move (`split_step`, `split_move`).  The names known are the same.  The invariant is
used for the thread of `σ₂` that steps: at an action it does not fault from its part alone, and the
names known support its tree. -/
theorem split_sim_sound_via_parts (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Sound M sem E u) :=
  proof_split_sim_sound_via_parts hW

end Sims

end Pool

end SSA
