module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundD.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSound.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **The first state**: with no old thread, the pool beside the liberal environment is the pool
beside `E`. -/
theorem libJoinF_start (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X} {q : E.Q} (hG : G ⊆ D)
    (hK : Known E D ρ q) (hfit : Fits sem ρ (E.part q)) :
    LibJoinF M sem E G 1 (D, ρ, LibSt.start S X (E.part q) q) (D, ρ, q) ρ :=
  proof_libJoinF_start hW hE hI hM hsem hG hK hfit

/-- A thread at `⊥`, of the pool or of the old pool, is a thread of the one pool at `⊥`. -/
theorem libJoinF_atBot {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hb : v.2.1.AtBot ∨ v.2.2.pool.AtBot) : u.2.1.AtBot :=
  proof_libJoinF_atBot h hb

/-- **A step** of the pool beside the liberal environment is a step of the one pool. -/
theorem libJoinF_step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hs : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧ LibJoinF M sem E G π' v' u' m' :=
  proof_libJoinF_step hW hE hI hM hL hsem hTok hN F h hs

/-- **A move** of the liberal environment, with the mark `acc`, is a step of the one pool (a step
of an old thread; it is marked only where `F` holds), or a move of `E` with the mark `acc`. -/
theorem libJoinF_move (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {acc : Bool}
    (h : LibJoinF M sem E G π v u m) (hm : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move v acc v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (((acc = true → F v.2.2.env) ∧ (sys M sem E).step u u') ∨ (sys M sem E).move u acc u') ∧
      LibJoinF M sem E G π' v' u' m' :=
  proof_libJoinF_move hW hE hI hM hL hsem hTok hN F h hm

/-- **On a finite run.** -/
theorem libJoinF_reach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hr : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach v v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).Reach u u' ∧ LibJoinF M sem E G π' v' u' m' :=
  proof_libJoinF_reach hW hE hI hM hL hsem hTok hN F h hr

/-- **A divergence** of the pool beside the liberal environment is one of the one pool. -/
theorem libJoinF_div (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hd : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Div v) :
    (sys M sem E).Div u :=
  proof_libJoinF_div hW hE hI hM hL hsem hTok hN F h hd

/-- **A run in which steps count** beside the liberal environment gives one beside `E`. -/
theorem libJoinF_live_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hi : (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf v) :
    (V6807f849.Sys.live (sys M sem E)).Inf u :=
  proof_libJoinF_live_inf hW hE hI hM hL hsem hTok hN F h hi

/-- **A run with infinitely many marked moves** beside the liberal environment in which no step of
an old thread is marked gives one beside `E`. -/
theorem libJoinF_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m)
    (hi : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf v) :
    (sys M sem E).Inf u :=
  proof_libJoinF_inf hW hE hI hM hL hsem hTok hN h hi

end

end SSA.Ve4af7af9.SC.Pool
