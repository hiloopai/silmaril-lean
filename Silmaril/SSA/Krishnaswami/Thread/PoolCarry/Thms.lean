module

public import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolCarry

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolCarry.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-! ## Finite maps -/

section FMaps

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸]

theorem fmap_insert_comm (m : FMap 𝔸 β) {a b : 𝔸} (h : a ≠ b) (x y : β) :
    (m.insert a x).insert b y = (m.insert b y).insert a x :=
  proof_fmap_insert_comm m h x y

theorem fmap_erase_insert_comm (m : FMap 𝔸 β) {a b : 𝔸} (h : a ≠ b) (x : β) :
    (m.insert a x).erase b = (m.erase b).insert a x :=
  proof_fmap_erase_insert_comm m h x

theorem fmap_erase_insert_self (m : FMap 𝔸 β) (a : 𝔸) (x : β) :
    (m.insert a x).erase a = m.erase a :=
  proof_fmap_erase_insert_self m a x

theorem fmap_insert_eq_self {m : FMap 𝔸 β} {a : 𝔸} {x : β} (h : m.val a = some x) :
    m.insert a x = m :=
  proof_fmap_insert_eq_self h

theorem fmap_single_insert (a : 𝔸) (x y : β) : (FMap.single a x).insert a y = FMap.single a y :=
  proof_fmap_single_insert a x y

end FMaps

/-- A part `fr` of the slot `i` goes to the slot `j`: the product is the same. -/
theorem bigJoin_shift {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {a fr x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) (ha : Join a fr (f i)) :
    ∃ b, Join (f j) fr b ∧ BigJoin (Function.update (Function.update f j b) i a) s x :=
  proof_bigJoin_shift hi hj hij hx ha

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A node, with a smaller part -/

/-- A node done with the part `gf`, which has the part `g` in it, is done with `g`, if it can be
done with `g` on some table.  The table gives the entries, and the other table what is asked of
the part. -/
theorem TAct.restrict {T₀ T₀' T T' : Tbl 𝔸 W Fml} {g g' gf g'f : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h₀ : TAct sem T₀ g l T₀' g') (h : TAct sem T gf l T' g'f) (hsub : Sub g gf) :
    TAct sem T g l T' g' :=
  TAct.proof_restrict h₀ h hsub

/-! ## A node of the environment, with a frame -/

/-- A node that the environment does with the part `g` is the same node done with `g · f`, if the
part after composes with `f`. -/
theorem EAct.frame {T T' : Tbl 𝔸 W Fml} {g g' f gf g'f : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hgf : Join g f gf) (hgf' : Join g' f g'f) :
    EAct sem T gf l T' g'f :=
  EAct.proof_frame h hgf hgf'

/-- A node that the environment does with the part `g · f`, to a part `g' · f`, is done with `g`, if
it can be done with `g` on some table.  The table gives the entries, and the other table what is
asked of the part.  A `stop` asks for the run token only, and that is in `g`, since it is not in
`g' · f`. -/
theorem EAct.restrict {T₀ T₀' T T' : Tbl 𝔸 W Fml} {g g' f gf g'f : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h₀ : EAct sem T₀ g l T₀' g') (h : EAct sem T gf l T' g'f)
    (hgf : Join g f gf) (hgf' : Join g' f g'f) : EAct sem T g l T' g' :=
  EAct.proof_restrict h₀ h hgf hgf'

theorem Move.ok {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : MvOk sem g l g' :=
  Move.proof_ok h

/-- A label that can be a move, permuted, can be the permuted move. -/
theorem MvOk.smul [Nominal 𝔸 X]
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} (h : MvOk sem g l g') :
    MvOk sem (π • g) (π • l) (π • g') :=
  MvOk.proof_smul hsem π h

/-- A move with the part `g` is the move with the part `g · f`. -/
theorem Move.frame {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf g'f : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g') (hgf : Join g f gf)
    (hgf' : Join g' f g'f) : Move sem σ gf l σ' g'f :=
  Move.proof_frame h hgf hgf'

/-- A move with the part `g · f`, to the part `g' · f`, whose label can be a move from `g` to `g'`, is
the move with `g`. -/
theorem Move.restrict {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf g'f : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : Move sem σ gf l σ' g'f) (hok : MvOk sem g l g')
    (hgf : Join g f gf) (hgf' : Join g' f g'f) : Move sem σ g l σ' g' :=
  Move.proof_restrict h hok hgf hgf'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The thread that takes a step is in the pool. -/
theorem Step.mem_pool {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : t ∈ σ.pool.dom := by
  cases h <;> exact FMap.mem_dom_of_eq_some (by assumption)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Carries.flip {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop}
    (h : Carries R ok) : Carries (fun σ τ => R τ σ) ok :=
  ⟨fun T hR => h.tbl T hR, fun c p hR hs => h.setThr c p hR hs, fun hR hs => h.dropThr hR hs,
    fun x p hR hs => h.putOut x p hR hs, fun hR hs => h.dropOut hR hs,
    fun Q hR hs => h.setTok Q hR hs, fun hR hs => h.dropTok hR hs⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step, in another pool.**  Let the pool `τ` be in `R` with `σ`, with the same table and the
same thread `s` with the same run token, and let the product of the rest be the same beside `g'` as it is in `σ` beside `g`.
Then a step of `s` in `σ` is a step of `s` in `τ`, and the pools after are in `R`.  The new id of a
`fork` is new in `τ`: it has no run token in the whole of `σ`; and a thread that stops with no entry leaves its part in the rest of `τ`. -/
theorem Step.carry {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop}
    (hc : Carries R ok) {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hR : R σ τ) (hok : ok s)
    (htbl : τ.toTbl = σ.toTbl) (hs : τ.pool.val s = σ.pool.val s)
    (htok : τ.tok.val s = σ.tok.val s)
    (hprod : ∀ e, BigJoin (σ.part g) (σ.slots.erase (.thr s)) e →
      BigJoin (τ.part g') (τ.slots.erase (.thr s)) e)
    (hfork : ∀ a z, B = {a} → a ∉ σ.pool.dom → a ∉ σ.out.dom →
      BigJoin (σ.part g) σ.slots z → a ∉ z.2.2.2.dom → a ∉ τ.pool.dom ∧ a ∉ τ.out.dom ∧ ok a)
    (hrest : ∀ c p r', σ.pool.val s = some (c, p) → Join p σ.rest r' →
      ∃ r'', Join p τ.rest r'' ∧ R ((σ.dropThr s).setRest r') ((τ.dropThr s).setRest r'')) :
    ∃ τ', Step M sem τ g' s B N τ' ∧ R σ' τ' :=
  Step.proof_carry hc h hR hok htbl hs htok hprod hfork hrest

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move, beside another pool.**  A move of the environment beside `σ` is the move beside a
pool `τ` in `R` with `σ`, with the same table.  The new name of a node is new for `τ`; and a result
that leaves the outbox is in the outbox of `τ`. -/
theorem Move.carry {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop}
    (hc : Carries R ok) {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hR : R σ τ) (htbl : τ.toTbl = σ.toTbl)
    (hnew : ∀ l₀, l = .node l₀ → Disjoint l₀.new (σ.pool.dom ∪ σ.out.dom) →
      Disjoint l₀.new (τ.pool.dom ∪ τ.out.dom))
    (hcont : ∀ t x p o, l = .cont t x p o →
      τ.out.val t = σ.out.val t ∧ τ.tok.val t = σ.tok.val t ∧ ok t) :
    ∃ τ', Move sem τ g l τ' g' ∧ R σ' τ' :=
  Move.proof_carry hc h hR htbl hnew hcont

end Pool

end SSA
