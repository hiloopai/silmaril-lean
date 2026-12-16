module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolAdvanceRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolLocalFirst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLocalFirst.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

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

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **(A6) for a pool of any size: a local thread that always ends runs first.**  The thread `s` of a
good pool beside an environment with names, whose names are known, is at `c ; k` with the part `p`.
The tree `c` has only actions of the model that do not consult the frame, and it is safe in the
total mode with `p`.  Then what the pool shows, it shows after steps of `s` alone, by which `s` comes
to `k y` for some `y`: that a finite run comes to a state in `Φ`, and diverges there if `d`, up to a
renaming that fixes the names known, and that a run is infinite. -/
theorem local_first_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : Sound M sem E (D, σ, q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    RunsFirst M sem E s D σ q c k :=
  proof_local_first_sound hW hE hI hP hsem ht hsafe hloc k hD hK hG hs

/-- **The local steps of a thread first**, for a good pool: each thread is safe. -/
theorem local_first_via_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    RunsFirst M sem E s D σ q c k :=
  local_first_sound hW hE hI hP hsem ht hsafe hloc k hD hK (GoodRev.sound (u := (D, σ, q)) hG) hs

end Pool

end SSA
