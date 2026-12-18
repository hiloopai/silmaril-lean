module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStopA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V96c4f21a.SC.Pool (FwdAt FwdMoveTo)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
/-- The tokens of a part without one run token are among those of the part. -/
theorem fts_tkn_erase (g : Part 𝔸 W Fml) (t : 𝔸) :
    tkn ((g.1, g.2.1, g.2.2.1, g.2.2.2.erase t) : Part 𝔸 W Fml) ⊆ tkn g :=
  proof_fts_tkn_erase g t

/-- **The real move of a `stop` of a thread of the rest, read.**  Either the real table has the thread
running, with the formula of its run token, and the part goes to the entry (the rest drops the thread
and its run token); or the real table has no entry, and the part goes to the rest slot. -/
theorem fts_real {ρ ρ' : Cfg 𝔸 S W Fml Y} {ga ga' gL : Part 𝔸 W Fml} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml} {B N : Finset 𝔸} {s₁ : 𝔸}
    (hprodR : BigJoin (ρ.part gL) ρ.slots ga)
    (hbs : BStep M sem ρ s₁ B N (.node (.stop s p)) ρ')
    (hbj : BigJoin (ρ'.part gL) ρ'.slots ga')
    (hMv : Move sem σr ga (.node (.stop s p)) σr' ga')
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) :
    (σr.th.val s = some (Q, .running) ∧ σr' = σr.withTbl (σr.toTbl.thIns s (Q, .stopped p)) ∧
      ρ' = (ρ.dropThr s).dropTok s) ∨
    (σr.th.val s = none ∧ σr' = σr ∧
      ∃ r'', Join p ρ.rest r'' ∧ ρ' = ((ρ.dropThr s).setRest r'').dropTok s) :=
  proof_fts_real hprodR hbs hbj hMv ht htok

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

/-- **The thread of the lazy rest that stops**: the real thread `s` of the rest is the thread `θ s` of the
lazy rest, a name that the bindings to come fix, at the tree and the part renamed by
`μ = (bdPerm pre)⁻¹ * θ`, with the run token renamed; the result of the round is taken, and the
invariants of the lazy side hold. -/
theorem fts_ctx {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) :
    ρ.pool ≠ FMap.empty ∧ σr.out = FMap.empty ∧
    BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env) ∧
    bdPerm pre (θ s) = θ s ∧ ((bdPerm pre)⁻¹ * θ) s = θ s ∧
    x.pool.pool = ((bdPerm pre)⁻¹ * θ) • ρ.pool ∧ x.pool.tok = ((bdPerm pre)⁻¹ * θ) • ρ.tok ∧
    x.pool.pool.val (θ s) = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
      ((bdPerm pre)⁻¹ * θ) • p) ∧
    x.pool.tok.val (θ s) = some (((bdPerm pre)⁻¹ * θ) • Q) :=
  proof_fts_ctx hat ht htok

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
/-- **The part shown after a run token at a name outside `priv` leaves the product**: the part shown
before, without that run token. -/
theorem fts_shown_erase {Q₀ : Type u} {x y : LzSt 𝔸 S W Fml Y Q₀} {t : 𝔸}
    (hlk : y.pool.lk = x.pool.lk) (hpr : y.priv = x.priv)
    (hprod : y.prod = (x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t))
    (ht : t ∉ x.priv) :
    (LzSt.shown y) = ((LzSt.shown x).1, (LzSt.shown x).2.1, (LzSt.shown x).2.2.1, (LzSt.shown x).2.2.2.erase t) :=
  proof_fts_shown_erase hlk hpr hprod ht

/-- **At the id of a thread of the rest that the rest did not fork**, the own table has no entry, and
the real table is the table of the lazy pool. -/
theorem fts_tbl_out {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hI : BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    {s : 𝔸} (hfix : bdPerm pre (θ s) = θ s) (hmem : θ s ∈ x.pool.pool.dom)
    (hpriv : θ s ∉ x.priv) :
    x.pool.th.val (θ s) = none ∧ (σr.th.val s).map (fun e => θ • e) = σl.th.val (θ s) :=
  proof_fts_tbl_out hat hI hfix hmem hpriv

/-- **A `stop` of a thread of the rest that the rest forked** (its id is of `priv`).  The lazy answer is
`LzThr.own` (plain): the thread stops in the own table, in the entry if it has one (`Step.stop`), to the
rest slot if not (`Step.stopRest`, it was detached).  The run token that goes is at a name of `priv`, so
the part shown does not change, and the move is quiet. -/
theorem fts_priv {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr ga z)
    (hb : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) (ρ, ga, o) ∅ ∅ (.node (.stop s p)) (ρ', ga', o))
    (hacc : acc = true → F o.env)
    (hMv : Move sem σr ga (.node (.stop s p)) σr' ga') (hF : Fits sem σr' ga')
    (ho : ρ'.out = FMap.empty) (hkp : ρ'.pool ≠ FMap.empty) (ho' : σr'.out = FMap.empty)
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) (hpQ : p ∈ sem Q)
    (hpriv : θ s ∈ x.priv) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', ga', o))
      (Dl, σl, Sum.inl x) :=
  proof_fts_priv H hat hfit hb hacc hMv hF ho hkp ho' ht htok hpQ hpriv

end

end SSA.V13afee2b.SC.Pool
