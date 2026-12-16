module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLocalFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of the thread `s` at an action of the model, at a node that is known: the whole, the
product of the other slots, and the outcome. -/
theorem SStep.inv {s : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {k₀ : S.Kind} {v₀ : S.Arg k₀}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : SStep M sem E s (D, σ, q) u')
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) :
    ∃ (z e : Part 𝔸 W Fml) (B : Finset 𝔸) (b : S.Ret k₀) (w' h' : W),
      FitsAt sem σ (E.part q) z ∧ BigJoin (σ.part (E.part q)) (σ.slots.erase (.thr s)) e ∧
      Join p e z ∧ M.ActStep ⟨k₀, v₀⟩ z.1 B b w' ∧ Join h' e.1 w' ∧
      Disjoint B (D ∪ supp z.1) ∧
      u' = (D ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1, σ.setThr s (κ b) (h', p.2), q) :=
  SStep.proof_inv h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- They are steps of the thread alone. -/
theorem TRun.srun {s : 𝔸} {Y : Type u} {k : Y → Tree (thrSigF 𝔸 Fml S).R X}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Y}
    (h : TRun M sem E s k c u y u') : SRun M sem E s u u' :=
  TRun.proof_srun h

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **(A6) for a pool of any size: a local thread that always ends runs first.**  The thread `s` of a
good pool beside an environment with names, whose names are known, is at `c ; k` with the part `p`.
The tree `c` has only actions of the model that do not consult the frame, and it is safe in the
total mode with `p`.  Then what the pool shows, it shows after steps of `s` alone, by which `s` comes
to `k y` for some `y`: that a finite run comes to a state in `Φ`, and diverges there if `d`, up to a
renaming that fixes the names known, and that a run is infinite. -/
theorem local_first (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    RunsFirst M sem E s D σ q c k :=
  proof_local_first hW hE hI hP hsem ht hsafe hloc k hD hK hG hs

end Pool

end SSA
