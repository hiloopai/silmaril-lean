module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDetachA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDetachA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrDetachA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt markHeld stripTok)
open _root_.SSA.V96c4f21a.SC.Pool (FwdMoveTo)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- Marking the cells of `H` held, beside a part with no cell (a copy of the private
`markHeld_join_nocell` of `PoolLazyBackEnv.lean`). -/
theorem ftd_markHeld_join_nocell {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : e.2.2.1 = emp) : Join (markHeld H a) e (markHeld H b) :=
  proof_ftd_markHeld_join_nocell h he

/-- The names of a handle (a copy of the private `supp_hdl_sub` of `PoolLazyBackInvEnv.lean`). -/
theorem ftd_supp_hdl_sub (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (hdl W a Q) ⊆ {a} ∪ supp Q :=
  proof_ftd_supp_hdl_sub a Q

/-- The part of an entry of a thread, renamed. -/
theorem ftd_thrE_part_smul (π : FinPerm 𝔸) (e : ThrE (Part 𝔸 W Fml)) :
    (π • e).part = π • e.part :=
  proof_ftd_thrE_part_smul π e

/-- A formula whose parts are all empty, renamed. -/
theorem ftd_sem_emp
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Fml} (hQ : ∀ pq ∈ sem Q, pq = emp) (π : FinPerm 𝔸) :
    ∀ pq ∈ sem (π • Q), pq = emp :=
  proof_ftd_sem_emp hsem hQ π

/-- **The product after a thread gives a handle away**, on a table that is not that of the pool: the
product without the handle. -/
theorem ftd_prod_thr {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {t n : 𝔸}
    {Q : Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p' (hdl W n Q) p) :
    BigJoin ((σ.setThr t c' p').part g) (σ.setThr t c' p').slots
        ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) ∧
      Join ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) (hdl W n Q) z :=
  proof_ftd_prod_thr hz ht hj

/-- **The product after a `detach` in the table**: the thread gives the handle away and the entry, whose
part is empty, goes. -/
theorem ftd_prod_detach {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {t n : 𝔸}
    {Q Q' : Fml} {e : ThrE (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p' (hdl W n Q) p) (hth : σ.th.val n = some (Q', e)) (he : e.part = emp) :
    BigJoin (((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').part g)
        ((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').slots
        ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) ∧
      Join ((z.1, z.2.1.erase n, z.2.2) : Part 𝔸 W Fml) (hdl W n Q) z :=
  proof_ftd_prod_detach hz ht hj hth he

/-- **The product after a `detach` in the table with the handle parked**: the thread gives the handle
to the rest slot, and the entry, whose part is empty, goes; the product is the same. -/
theorem ftd_prod_park {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {t n : 𝔸}
    {Q Q' : Fml} {e : ThrE (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p' (hdl W n Q) p) (hth : σ.th.val n = some (Q', e)) (he : e.part = emp) :
    ∃ r' : Part 𝔸 W Fml, Join σ.rest (hdl W n Q) r' ∧
      BigJoin ((((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').setRest r').part g)
        (((σ.withTbl (σ.toTbl.thDel n)).setThr t c' p').setRest r').slots z :=
  proof_ftd_prod_park hz ht hj hth he

/-- **The part shown, without a handle** at a name that the rest did not make. -/
theorem ftd_shown_hdl {H P : Finset 𝔸} {y z : Part 𝔸 W Fml} {n : 𝔸} {Q : Fml}
    (hj : Join y (hdl W n Q) z) (hn : n ∉ P) :
    Join (markHeld H (stripTok P y)) (hdl W n Q) (markHeld H (stripTok P z)) :=
  proof_ftd_shown_hdl hj hn

/-- **The case of an entry of the table of the pool that is no copy**: the real table reads the lazy
table at `μ a`.  The lazy answer is `LzThr.out`: the thread `μ s` of the lazy rest detaches `μ a` (on a
table of its own, which `BStep` does not look at), the product loses the handle, and the lazy pool does
the `detach` on its table with the part shown.  The rest is `fwdThr_out_skel`. -/
theorem ftd_out {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {Jr : Zr → Part 𝔸 W Fml → Prop} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {z : Part 𝔸 W Fml}
    {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml} {s a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p' : Part 𝔸 W Fml} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} {μ : FinPerm 𝔸}
    (C : FtdCtx M sem E fz own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl σl zl s a κ p
      p' Q e μ)
    (hA : μ a ∉ (bdPerm pre • x.pool).th.dom) (hpk : μ a ∉ x.park.2.1.dom)
    (hσl : σl.th.val (μ a) = some (θ • (Q, e))) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) (Dl, σl, Sum.inl x) :=
  proof_ftd_out C hA hpk hσl

end

end SSA.V13afee2b.SC.Pool
