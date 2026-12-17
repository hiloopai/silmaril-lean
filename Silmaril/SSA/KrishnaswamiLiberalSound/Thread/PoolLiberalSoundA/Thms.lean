module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundA.lean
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

/-- The unit without the tokens of a set. -/
theorem stripTok_emp' (P : Finset 𝔸) : stripTok P (emp : Part 𝔸 W Fml) = emp :=
  proof_stripTok_emp' P

/-- **A node, with a part whose tokens outside `P` are in a part of the larger part** of a node on
the table `T`: the node is done with the part on `T`.  The name of the entry is not of `P`. -/
theorem TAct.restrictS {T₀ T₀' T T' : Tbl 𝔸 W Fml} {g g' gf g'f : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸} (h₀ : TAct sem T₀ g l T₀' g') (h : TAct sem T gf l T' g'f)
    (hsub : Sub (stripTok P g) gf) (hn : (Lbl.ent l) ∉ P) : TAct sem T g l T' g' :=
  TAct.proof_restrictS h₀ h hsub hn

/-- **The product of a pool with another part of the environment**: with the state of the model of
one product and the tokens of another, it is defined. -/
theorem Cfg.prod_reenv {σ : Cfg 𝔸 S W Fml X} {a b c x y : Part 𝔸 W Fml}
    (hx : BigJoin (σ.part a) σ.slots x) (hy : BigJoin (σ.part b) σ.slots y)
    (h1 : c.1 = b.1) (h2 : c.2 = a.2) :
    BigJoin (σ.part c) σ.slots ((y.1, x.2) : Part 𝔸 W Fml) :=
  Cfg.proof_prod_reenv hx hy h1 h2

theorem TokRel.of_eq {σ σ' : Cfg 𝔸 S W Fml X} {z z' : Part 𝔸 W Fml}
    (hz : z'.2.2.2 = z.2.2.2) (hth : ∀ a, σ'.th.val a = none → σ.th.val a = none) :
    TokRel sem σ σ' z z' :=
  TokRel.proof_of_eq hz hth

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The run tokens after a step**: a run token of the whole after a step, at an id with no entry,
is one before, at an id with no entry, or it is the token of a thread that a `detach` has taken out
of the table, whose formula has only the unit. -/
theorem Step.runs {σ σ' : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g) σ'.slots z') : TokRel sem σ σ' z z' :=
  Step.proof_runs h hF hz'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The run tokens of a pool after a step are those before, and names that it makes. -/
theorem Step.tok_dom {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : σ'.tok.dom ⊆ σ.tok.dom ∪ B :=
  Step.proof_tok_dom h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.setRest_coreA (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) :
    (((σ.setRest r).slots.erase .env).erase .rest) = ((σ.slots.erase .env).erase .rest) ∧
      ∀ i ∈ ((σ.slots.erase .env).erase .rest), (σ.setRest r).part emp i = σ.part emp i :=
  Cfg.proof_setRest_coreA σ r

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A part `F` of the environment goes to the rest.** -/
theorem FitsAt.shiftIn {σ : Cfg 𝔸 S W Fml X} {g F gF z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ gF z) (hj : Join g F gF) :
    ∃ r₂, Join σ.rest F r₂ ∧ FitsAt sem (σ.setRest r₂) g z :=
  FitsAt.proof_shiftIn hF hj

theorem stripTok_fst' (P : Finset 𝔸) (g : Part 𝔸 W Fml) : (stripTok P g).1 = g.1 :=
  proof_stripTok_fst' P g

/-- The agreement of a table with a whole reads only its tokens. -/
theorem Tbl.Agree.of_snd {T : Tbl 𝔸 W Fml} {z z' : Part 𝔸 W Fml} (h : T.Agree z)
    (e : z'.2 = z.2) : T.Agree z' :=
  Tbl.Agree.proof_of_snd h e

/-- A fit at another part of the environment, with a whole with the same tokens. -/
theorem FitsAt.reenv {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (h : FitsAt sem σ g z)
    (hz : BigJoin (σ.part g') σ.slots z') (e : z'.2 = z.2) : FitsAt sem σ g' z' :=
  FitsAt.proof_reenv h hz e

/-- The tokens of the whole of a pool depend only on the tokens of the part of the environment. -/
theorem Cfg.whole_snd {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (he : g.2 = g'.2)
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z') : z.2 = z'.2 :=
  Cfg.proof_whole_snd he hz hz'

/-- A node that is plain, on a table that agrees with a whole whose run tokens it keeps. -/
theorem TAct.tokRel_plain {T T' : Tbl 𝔸 W Fml} {p p' z z' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hl : l.plain) (hA : T.Agree z) (hz : z'.2.2.2 = z.2.2.2) :
    ∀ (a : 𝔸) (x : Excl Fml), z'.2.2.2.val a = some x → T'.th.val a = none →
      (z.2.2.2.val a = some x ∧ T.th.val a = none) ∨ ∀ q ∈ sem x.val, q = emp :=
  TAct.proof_tokRel_plain h hl hA hz

/-- **A node of the environment keeps the fit**, if a `fork` makes an id with no run token; and the
run tokens of the whole after are related to those before. -/
theorem EAct.fitsAt_runs {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g l T' g') (hF : FitsAt sem σ g z)
    (hfk : ∀ a Q, l = .fork a Q → a ∉ z.2.2.2.dom) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' ∧ TokRel sem σ (σ.withTbl T') z z' :=
  EAct.proof_fitsAt_runs h hF hfk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The clause is kept** where the run tokens are related, and the names that come into `P` are
names of no token of a part of a formula of a run token before. -/
theorem LooseAt.of_tokRel {P P' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {z z' : Part 𝔸 W Fml}
    (h : LooseAt sem P σ z) (hr : TokRel sem σ σ' z z') (hPP : P ⊆ P')
    (hfresh : ∀ (a : 𝔸) (Q : Fml), z.2.2.2.val a = some ⟨Q⟩ → ∀ p ∈ sem Q,
      Disjoint (tkn p) (P' \ P)) : LooseAt sem P' σ' z' :=
  LooseAt.proof_of_tokRel h hr hPP hfresh

end

end SSA.Ve4af7af9.SC.Pool
