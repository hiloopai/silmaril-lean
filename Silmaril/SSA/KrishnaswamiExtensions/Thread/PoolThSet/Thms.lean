module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolThSet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolThSet.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-- **A node that is not at the thread `a`** is done in the same way on the table whose entry of `a`
is `o`, and it leaves the entry of `a` as it was. -/
theorem TAct.thSet {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {a : 𝔸} (hl : l.thrOf ≠ some a)
    (o : Option (Fml × ThrE (Part 𝔸 W Fml))) :
    TAct sem (T.thSet a o) g l (T'.thSet a o) g' ∧ T'.th.val a = T.th.val a :=
  TAct.proof_thSet h hl o

/-- **A node of the environment that is not at the thread `a`** is done in the same way on the
table whose entry of `a` is `o`, and it leaves the entry of `a` as it was. -/
theorem EAct.thSet {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') {a : 𝔸} (hl : l.thrOf ≠ some a)
    (o : Option (Fml × ThrE (Part 𝔸 W Fml))) :
    EAct sem (T.thSet a o) g l (T'.thSet a o) g' ∧ T'.th.val a = T.th.val a :=
  EAct.proof_thSet h hl o

/-- A part that composes with a part with the handle of `a` has no handle of `a`. -/
theorem no_hdl_of_join {a : 𝔸} {Q : Fml} {x p p₀ y : Part 𝔸 W Fml} (h : Join x p y)
    (hj : Join p₀ (hdl W a Q) p) : x.2.1.val a = none :=
  proof_no_hdl_of_join h hj

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step, in a pool whose table has another entry of `a`.**  Let the pool `τ` be in `R` with `σ`,
with the table of `σ` but for the entry of `a`, which is `o`, and with the same thread `s` with the
same run token.  Let `s` not be `a`, let its part have no handle of `a`, and let the step not make
`a`.  Let `τ` have a whole beside `g'` where `σ` has one beside `g`, with the same state of the model
and no run token of a name that the step makes.  Then a step of `s` in `σ` is a step of `s` in `τ`,
and the pools after are in `R`. -/
theorem Step.carry_th {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop} {a : 𝔸}
    {o : Option (Fml × ThrE (Part 𝔸 W Fml))} (hc : CarriesTh R ok a o)
    {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hR : R σ τ) (hok : ok s)
    (htbl : τ.toTbl = σ.toTbl.thSet a o) (hsa : s ≠ a) (hB : a ∉ B)
    (hnh : ∀ c p, σ.pool.val s = some (c, p) → p.2.1.val a = none)
    (hs : τ.pool.val s = σ.pool.val s) (htok : τ.tok.val s = σ.tok.val s)
    (hwhole : ∀ z, BigJoin (σ.part g) σ.slots z → ∃ z', BigJoin (τ.part g') τ.slots z' ∧
      z'.1 = z.1 ∧ ∀ b ∈ B, b ∉ z.2.2.2.dom → b ∉ z'.2.2.2.dom)
    (hfork : ∀ b, B = {b} → b ∉ σ.pool.dom → b ∉ σ.out.dom →
      b ∉ τ.pool.dom ∧ b ∉ τ.out.dom ∧ ok b)
    (hrest : ∀ c p r', σ.pool.val s = some (c, p) → Join p σ.rest r' →
      ∃ r'', Join p τ.rest r'' ∧ R ((σ.dropThr s).setRest r') ((τ.dropThr s).setRest r'')) :
    ∃ τ', Step M sem τ g' s B N τ' ∧ R σ' τ' :=
  Step.proof_carry_th hc h hR hok htbl hsa hB hnh hs htok hwhole hfork hrest

end Pool

end SSA
