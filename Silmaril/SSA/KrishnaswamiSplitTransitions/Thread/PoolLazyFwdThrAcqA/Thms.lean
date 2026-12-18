module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcqA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcqA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrAcqA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The slots of the lazy rest on the real side.**  After the result of the round is taken, each slot
of the pool of the lazy rest is a part `q₁`, with the tokens parked beside it at the rest slot, and
`q₁` renamed by the bindings to come is a sub-part of a slot `j` of the real pool renamed by `θ` (its
environment slot: the real product; or an entry of the real table that reads the own table).  The slot
`j` is a lock only for a lock of the own table that is free, at the same name. -/
theorem fta_slots {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) :
    ∀ i ∈ x.pool.slots, ∃ (q₁ q₂ : Part 𝔸 W Fml) (j : Slot 𝔸),
      Join q₁ q₂ (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) i) ∧ (q₂ = emp ∨ q₂ = x.park) ∧
      j ∈ (θ • σr).slots ∧ Sub (bdPerm pre • q₁) ((θ • σr).part (θ • ga) j) ∧
      (∀ k, j = .lock k → i = .lock k ∧ ∃ R r', x.pool.lk.val k = some (R, .free r')) :=
  proof_fta_slots hat hρ

/-- After the result of the round is taken, the permutation of the bindings to come fixes the names
of the locks and of the threads of the own table. -/
theorem fta_fix_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) {n : 𝔸} (hn : n ∈ x.pool.lk.dom ∪ x.pool.th.dom) :
    bdPerm pre n = n :=
  proof_fta_fix_own hat hρ hn

/-- **The cell of a lock that is free in the real table is not held in the lazy product**, at a name
that the bindings to come fix and that is a lock of the own table or of no table of the rest
(the tokens parked are at no lock of the own table). -/
theorem fta_cellFree_prod {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga zr : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) (hz : FitsAt sem σr ga zr) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (hl : σr.lk.val ℓ = some (R, .free r)) (hn : bdPerm pre (θ ℓ) = θ ℓ)
    (hpk : θ ℓ ∉ x.park.2.2.1.dom) :
    CellFree (θ ℓ) x.prod :=
  proof_fta_cellFree_prod hsem hat hρ hz hl hn hpk

end

end SSA.Vf590ad4c.SC.Pool
