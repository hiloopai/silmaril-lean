module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrAcqA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrAcqA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrAcqA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt stripTok)
open _root_.SSA.V96c4f21a.SC.Pool (FwdAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- A part is a sub-part of itself. -/
theorem fta_sub_refl (a : Part 𝔸 W Fml) : Sub a a :=
  proof_fta_sub_refl a

/-- The unit is a sub-part of any part. -/
theorem fta_emp_sub (a : Part 𝔸 W Fml) : Sub emp a :=
  proof_fta_emp_sub a

/-- A sub-part, renamed. -/
theorem fta_sub_smul (π : FinPerm 𝔸) {a b : Part 𝔸 W Fml} (h : Sub a b) : Sub (π • a) (π • b) :=
  proof_fta_sub_smul π h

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
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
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
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) {n : 𝔸} (hn : n ∈ x.pool.lk.dom ∪ x.pool.th.dom) :
    bdPerm pre n = n :=
  proof_fta_fix_own hat hρ hn

/-- The tokens of a part without some are some of its tokens. -/
theorem fta_tkn_stripTok_sub (A : Finset 𝔸) (z : Part 𝔸 W Fml) : tkn (stripTok A z) ⊆ tkn z :=
  proof_fta_tkn_stripTok_sub A z

/-- The tokens of `z'` are those of `z` when the two are the same without the tokens at `n`, and `z`
has a token at `n`. -/
theorem fta_tkn_of_strip {z z' : Part 𝔸 W Fml} {n : 𝔸}
    (h : stripTok {n} z' = stripTok {n} z) (hn : n ∈ tkn z) : tkn z' ⊆ tkn z :=
  proof_fta_tkn_of_strip h hn

/-- **The part shown is the same** after a step that changes the own table only at a lock of `priv`,
keeps `priv`, and keeps the product without the tokens at that lock. -/
theorem fta_shown_eq_priv {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {n : 𝔸}
    (hlk : ∀ m, m ≠ n → x'.pool.lk.val m = x.pool.lk.val m) (hdom : x'.pool.lk.dom = x.pool.lk.dom)
    (hpriv : x'.priv = x.priv) (hn : n ∈ x.priv)
    (hst : stripTok {n} x'.prod = stripTok {n} x.prod) : (LzSt.shown x') = (LzSt.shown x) :=
  proof_fta_shown_eq_priv hlk hdom hpriv hn hst

/-- A cell, renamed, at a name that the permutation fixes. -/
theorem fta_cellFree_smul {π : FinPerm 𝔸} {n : 𝔸} {y : Part 𝔸 W Fml} (hn : π n = n)
    (h : CellFree n (π • y)) : CellFree n y :=
  proof_fta_cellFree_smul hn h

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
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) (hz : FitsAt sem σr ga zr) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (hl : σr.lk.val ℓ = some (R, .free r)) (hn : bdPerm pre (θ ℓ) = θ ℓ)
    (hpk : θ ℓ ∉ x.park.2.2.1.dom) :
    CellFree (θ ℓ) x.prod :=
  proof_fta_cellFree_prod hsem hat hρ hz hl hn hpk

/-- **Two shares of a cell in one part have one formula**: a share in a sub-part `p`, and a share in
the part `g`. -/
theorem fta_cell_fml {p₀ p p₀' g : Part 𝔸 W Fml} {ℓ : 𝔸} {cl cl' : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) p) (hsub : Sub p g) (hj' : Join p₀' (cell W ℓ cl') g) :
    cl.fml = cl'.fml :=
  proof_fta_cell_fml hj hsub hj'

end

end SSA.V13afee2b.SC.Pool
