module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolThSet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolThSet.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A step of a pool, on a table with another entry of a thread (theorems.md (L2))

A law of threads relates two pools whose tables differ at the entry of one thread `a`: one of
the pools has joined, detached or forked it and the other has not.  A thread whose part has no
handle of `a`, and which is not `a`, does not look at that entry: its step is a step on the other
table.  This is `Step.carry` of `Thread/PoolCarry.lean`, for two tables.

* `Tbl.thSet T a o`: the table with the entry `o` of the thread `a`, or with none.
* `Lbl.thrOf`: the thread that a node is at.
* `TAct.thSet`, `EAct.thSet`: **a node that is not at `a`** is done in the same way on the table whose
  entry of `a` is `o`, and it leaves the entry of `a` as it was.
* `CarriesTh R ok a o`: the relation `R` between pools is kept when the table changes in both, to a
  table and to that table with the entry `o` of `a`; and when a thread, a run token or a result that
  is `ok` is put in both, or leaves both.
* `Step.carry_th`: **a step of a thread, in a pool whose table has the entry `o` of `a`.**  The wholes
  of the two pools have the same state of the model.
* `Step.carry_ren`: the same, for a thread that has another id in the second pool.
* `no_hdl_of_join`: a part that composes with a part with the handle of `a` has no handle of `a`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step, in a pool whose table has another entry of `a`.**  Let the pool `τ` be in `R` with `σ`,
with the table of `σ` but for the entry of `a`, which is `o`, and with the same thread `s` with the
same run token.  Let `s` not be `a`, let it not be at a `join` or a `detach` of `a` with the handle in
its part, and let the step not make `a`.  Let `τ` have a whole beside `g'` where `σ` has one beside `g`, with the same state of the model
and no run token of a name that the step makes.  Then a step of `s` in `σ` is a step of `s` in `τ`,
and the pools after are in `R`. -/
theorem Step.carry_th_of {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop} {a : 𝔸}
    {o : Option (Fml × ThrE (Part 𝔸 W Fml))} (hc : CarriesTh R ok a o)
    {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hR : R σ τ) (hok : ok s)
    (htbl : τ.toTbl = σ.toTbl.thSet a o) (hsa : s ≠ a) (hB : a ∉ B)
    (hnj : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q : Fml),
      σ.pool.val s = some (Tree.node ⟨.inr .join, b⟩ κ, p) → Join p₀ (hdl W b Q) p → b ≠ a)
    (hnd : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q : Fml),
      σ.pool.val s = some (Tree.node ⟨.inr .detach, b⟩ κ, p) → Join p₀ (hdl W b Q) p → b ≠ a)
    (hs : τ.pool.val s = σ.pool.val s) (htok : τ.tok.val s = σ.tok.val s)
    (hwhole : ∀ z, BigJoin (σ.part g) σ.slots z → ∃ z', BigJoin (τ.part g') τ.slots z' ∧
      z'.1 = z.1 ∧ ∀ b ∈ B, b ∉ z.2.2.2.dom → b ∉ z'.2.2.2.dom)
    (hfork : ∀ b, B = {b} → b ∉ σ.pool.dom → b ∉ σ.out.dom →
      b ∉ τ.pool.dom ∧ b ∉ τ.out.dom ∧ ok b)
    (hrest : ∀ c p r', σ.pool.val s = some (c, p) → Join p σ.rest r' →
      ∃ r'', Join p τ.rest r'' ∧ R ((σ.dropThr s).setRest r') ((τ.dropThr s).setRest r'')) :
    ∃ τ', Step M sem τ g' s B N τ' ∧ R σ' τ' :=
  Step.proof_carry_th_of hc h hR hok htbl hsa hB hnj hnd hs htok hwhole hfork hrest

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step, in a pool whose table has another entry of `a`, by a thread with another id.**  As
`Step.carry_th`, for the thread `s` of `σ` and the thread `s'` of `τ`, which have the same tree and the
same part: the relation is kept when the two are put.  The thread is not at `stop` or at `ret`. -/
theorem Step.carry_ren {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop} {a : 𝔸}
    {o : Option (Fml × ThrE (Part 𝔸 W Fml))} (hc : CarriesTh R ok a o)
    {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s s' : 𝔸} {B N : Finset 𝔸}
    (hmv : ∀ {σ τ : Cfg 𝔸 S W Fml X} (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      R σ τ → R (σ.setThr s c p) (τ.setThr s' c p))
    (h : Step M sem σ g s B N σ') (hR : R σ τ)
    (htbl : τ.toTbl = σ.toTbl.thSet a o) (hB : a ∉ B)
    (hnh : ∀ c p, σ.pool.val s = some (c, p) → p.2.1.val a = none)
    (hs : τ.pool.val s' = σ.pool.val s)
    (hret : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p))
    (hstop : ∀ κ p, σ.pool.val s ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hwhole : ∀ z, BigJoin (σ.part g) σ.slots z → ∃ z', BigJoin (τ.part g') τ.slots z' ∧
      z'.1 = z.1 ∧ ∀ b ∈ B, b ∉ z.2.2.2.dom → b ∉ z'.2.2.2.dom)
    (hfork : ∀ b, B = {b} → b ∉ σ.pool.dom → b ∉ σ.out.dom →
      b ∉ τ.pool.dom ∧ b ∉ τ.out.dom ∧ ok b) :
    ∃ τ', Step M sem τ g' s' B N τ' ∧ R σ' τ' :=
  Step.proof_carry_ren hc hmv h hR htbl hB hnh hs hret hstop hwhole hfork

end Pool

end SSA
