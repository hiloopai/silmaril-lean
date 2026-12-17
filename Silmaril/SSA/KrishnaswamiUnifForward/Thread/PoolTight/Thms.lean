module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolTight.Defs
import Silmaril.Proofs.SSA.KrishnaswamiUnifForward.Thread.PoolTight

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTight.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- A move of `E.tight` comes to know the names that it makes, and no other. -/
theorem Env.tight_move {E : SSA.Pool.Env 𝔸 W Fml X} {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : (Env.tight E).move q B N l acc q') : N = B :=
  Env.proof_tight_move h

/-- **`E.tight` has names**, if `E` has. -/
theorem Env.Named.tight {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : (Env.tight E).Named G :=
  Env.Named.proof_tight hN

/-- **A run beside `E` is a run beside `E.tight` in which fewer names are known**: a simulation, at
the same pool and state, with the names known of the second among those of the first. -/
theorem tight_sim (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) :
    Sys.Sim (sys M sem E) (sys M sem (Env.tight E)) (fun u v => v.2 = u.2 ∧ v.1 ⊆ u.1) :=
  proof_tight_sim E hN

/-- A simulation is one of the systems in which steps count. -/
theorem _root_.SSA.Vc314fd3e.Sys.Sim.live {St St' : Type*} {U : Sys St} {V : Sys St'}
    {R : St → St' → Prop} (hS : Sys.Sim U V R) : Sys.Sim (SSA.V6807f849.Sys.live U) (SSA.V6807f849.Sys.live V) R :=
  _root_.SSA.Vc314fd3e.Sys.Sim.proof_live hS

/-- **Back, as a simulation**: a run beside `E.tight` is, renamed, a run beside `E`.  The new names
of a transition are renamed off the names known beside `E` (`exists_more` with `s` those names). -/
theorem tight_back_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} (hN : E.Named D₀) :
    Sys.Sim (sys M sem (Env.tight E)) (sys M sem E) (TightRel E D₀) :=
  proof_tight_back_sim hW hE hsem hN

theorem tightRel_start {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q) :
    TightRel E D (D, σ, q) (D, σ, q) :=
  proof_tightRel_start hK

/-- **Back: a run with infinitely many marked moves beside `E.tight`**, from a state whose names are
known, gives one beside `E` from the same state.  The names that a move of `E` says known and that
`E.tight` does not are in the way only of names that are made later, and those are renamed. -/
theorem tight_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (h : (sys M sem (Env.tight E)).Inf (D, σ, q)) : (sys M sem E).Inf (D, σ, q) :=
  proof_tight_inf hW hE hsem hK h

/-- The same for a run in which steps count. -/
theorem tight_live_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (h : (SSA.V6807f849.Sys.live (sys M sem (Env.tight E))).Inf (D, σ, q)) : (SSA.V6807f849.Sys.live (sys M sem E)).Inf (D, σ, q) :=
  proof_tight_live_inf hW hE hsem hK h

/-- The same for a divergence: the steps of the pool beside the two are the same. -/
theorem tight_div {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : (sys M sem (Env.tight E)).Div (D, σ, q)) : (sys M sem E).Div (D, σ, q) :=
  proof_tight_div h

end

end SSA.Vc314fd3e.SC.Pool
