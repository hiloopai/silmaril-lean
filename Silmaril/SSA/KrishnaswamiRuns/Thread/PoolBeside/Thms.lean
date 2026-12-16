module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolBeside

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolBeside.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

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

/-- **(P2), a step of the second pool, apart.**  A step of a thread of `σ₂`, in `σ`, is a move beside
`σ₁`.  Of the thread it is asked that at an action of the model it does not fault from its part
alone, and that the names known support its tree: a thread with no fault has the first
(`not_thrFault_step`), and a safe thread has both (`Step.split_right_via_ok`). -/
theorem Step.split_right_of (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hnofault : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none)
    (hsup : Supports (↑D : Set 𝔸) c)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' :=
  Step.proof_split_right_of hW h hsp hside hF hnofault hsup hd hs₂

/-- **(P2), a step of the second pool, apart**, for a thread that is safe. -/
theorem Step.split_right_via_ok (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hsafe : M.SafeDRev sem Q Sp D c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' :=
  h.split_right_of hW hsp hside hF
    (fun k v κ e => (hsafe.unfold.base k v κ e emp p.1 (join_emp p.1)).1) hsafe.unfold.sup hd hs₂

/-! ## The two simulations -/

section Sims

variable {E : Env 𝔸 W Fml X}

/-- **(P2), apart.**  A pool `σ` beside `E`, none of whose runs comes to a fault, is simulated by `σ₁`
beside `E` with `σ₂`: a step of a thread of `σ₁` is its step, a step of a thread of `σ₂` is a move, and
a move of `E` is a move.  The names known are the same.  The invariant is used for the thread of
`σ₂` that steps: at an action it does not fault from its part alone, and the names known support
its tree. -/
theorem split_sim_sound (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Sound M sem E u) :=
  proof_split_sim_sound hW

/-- **(P2), apart**, for a good pool: `split_sim_sound`, with the invariant that each thread is safe. -/
theorem split_sim_via_sound (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ GoodRev M sem u.1 u.2.1 (E.part u.2.2)) :=
  (split_sim_sound hW).sub (fun _ _ h => ⟨h.1, h.2.1, GoodRev.sound h.2.2⟩)
    fun _ _ _ _ h ht h' => ⟨h'.1, h'.2.1, GoodRev.reach (Relation.ReflTransGen.single ht) h.2.2⟩

end Sims

end Pool

end SSA
