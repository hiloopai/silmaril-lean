module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrJoinA.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrJoinB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrJoinB.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The product after a `join` in the table of a pool**: the thread `t` gets what `a` left, the entry
of `a` goes; the product is that before without the handle of `a`. -/
theorem ftj_prod_join {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    {t a : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' pq : Part 𝔸 W Fml} {Q : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p))
    (hth : σ.th.val a = some (Q, .stopped pq)) (hj : Join p₀ (hdl W a Q) p)
    (hj' : Join p₀ pq p') :
    ∃ z', BigJoin (((σ.withTbl (σ.toTbl.thDel a)).setThr t c' p').part g)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t c' p').slots z' ∧ Join z' (hdl W a Q) z :=
  proof_ftj_prod_join hz ht hth hj hj'

/-- A filter of the domain of a map without one name at which the predicate fails. -/
theorem ftj_filter_erase {β : Type*} (m : FMap 𝔸 β) (c : 𝔸) (P : 𝔸 → Prop) [DecidablePred P]
    (h : ¬ P c) : (m.erase c).dom.filter P = m.dom.filter P :=
  proof_ftj_filter_erase m c P h

/-- **The product after a part is joined to the rest slot.** -/
theorem ftj_setRest_join {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g z' z k r' : Part 𝔸 W Fml}
    (hz' : BigJoin (σ.part g) σ.slots z') (hr : Join σ.rest k r') (hk : Join z' k z) :
    BigJoin ((σ.setRest r').part g) (σ.setRest r').slots z :=
  proof_ftj_setRest_join hz' hr hk

/-- Two slots of a product have no handle in common. -/
theorem ftj_hdl_apart {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} {i j : ι} (hx : BigJoin f s x) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    {n : 𝔸} (hn : n ∈ (f i).2.1.dom) : n ∉ (f j).2.1.dom :=
  proof_ftj_hdl_apart hx hi hj hij hn

/-- **A `join` by a thread of the rest of a thread of the own table** (an entry that the rest made, or a
private copy). -/
theorem ftj_own (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjAt M sem E fz own G Rs F τz d Jr fun θ pre x a _ =>
      x.pool.th.val ((bdPerm pre)⁻¹ (θ a)) ≠ none :=
  proof_ftj_own E fz own G Rs F τz d Jr

/-- **`FtjPrivOk`**: the entry joined is one that the rest made. -/
theorem ftj_priv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjPrivOk M sem E fz own G Rs F τz d Jr :=
  proof_ftj_priv E fz own G Rs F τz d Jr

/-- **`FtjCopyOk`**: the entry joined is a private copy of a thread. -/
theorem ftj_copy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtjCopyOk M sem E fz own G Rs F τz d Jr :=
  proof_ftj_copy E fz own G Rs F τz d Jr

end

end SSA.V13afee2b.SC.Pool
