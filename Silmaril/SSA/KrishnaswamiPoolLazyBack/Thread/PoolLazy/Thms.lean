module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision 2a3fbcd13e38ad185ed8acbcb285670799c42afa. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- A support of a state supports its pool, its product and the state of `E`, and has its stand-ins, the
names of its entries, the names of its bindings and the names seen. -/
theorem LzSt.supports_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y Q} :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.pool ∧ Supports (↑s : Set 𝔸) x.prod ∧
      Supports (↑s : Set 𝔸) x.env ∧ x.wait ⊆ s ∧ x.priv ⊆ s ∧
      (∀ b ∈ x.bound, b.1 ∈ s ∧ b.2 ∈ s) ∧ x.seen ⊆ s ∧ Supports (↑s : Set 𝔸) x.park :=
  LzSt.proof_supports_iff

/-- A support of the state has the names seen. -/
theorem LzSt.seen_subset {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y Q} (h : Supports (↑s : Set 𝔸) x) : x.seen ⊆ s :=
  LzSt.proof_seen_subset h

omit [Infinite 𝔸] in
/-- The part shown, permuted. -/
theorem LzSt.shown_smul {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) : (π • x).shown = π • x.shown :=
  LzSt.proof_shown_smul π x

variable {M : Machine 𝔸 S W}

/-- **A binding is to a name that the environment has not seen.** -/
theorem LzBd.one_not_seen {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {u : 𝔸}
    (h : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) : u ∉ x.seen :=
  LzBd.proof_one_not_seen h

section Lazy

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

omit [Infinite 𝔸] in
/-- A binding, permuted. -/
theorem LzSt.bind_smul (π : FinPerm 𝔸) (w u : 𝔸) (x : LzSt 𝔸 S W Fml Y E.Q) :
    π • x.bind w u = (π • x).bind (π w) (π u) :=
  LzSt.proof_bind_smul π w u x

omit [Infinite 𝔸] in
/-- The stand-ins after a binding: the stand-in bound is no more one. -/
theorem LzSt.bind_wait {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q} (hw : w ∈ x.wait)
    (hu : u ∉ x.wait) : (x.bind w u).wait = x.wait.erase w :=
  LzSt.proof_bind_wait hw hu

omit [Infinite 𝔸] in
/-- The stand-ins after a binding are stand-ins before it. -/
theorem LzSt.bind_wait_subset {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q} (hw : w ∈ x.wait) :
    (x.bind w u).wait ⊆ x.wait :=
  LzSt.proof_bind_wait_subset hw

/-- A support of a state with the two names supports the state after the binding. -/
theorem LzSt.supports_bind {s : Finset 𝔸} {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q}
    (hx : Supports (↑s : Set 𝔸) x) (hw : w ∈ s) (hu : u ∈ s) :
    Supports (↑s : Set 𝔸) (x.bind w u) :=
  LzSt.proof_supports_bind hx hw hu

/-- The bindings at a label, permuted. -/
theorem LzBd.smul (π : FinPerm 𝔸) {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) : LzBd (π • x) (π • l) (π • y) :=
  LzBd.proof_smul π h

/-- A binding is at a label that is not quiet, and the state after has the names of the state before
and those that the label gives. -/
theorem LzBd.made {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) :
    l ≠ .quiet ∧ ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ l.given) : Set 𝔸) y :=
  LzBd.proof_made h

/-- A binding is at a label that names no stand-in that is not bound, and it makes no stand-in. -/
theorem LzBd.conf {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) :
    Disjoint l.names x.wait ∧ y.wait ⊆ x.wait :=
  LzBd.proof_conf h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- What a step in the own table is, permuted. -/
theorem OwnKind.smul (π : FinPerm 𝔸) {σ₂ : Cfg 𝔸 S W Fml Y} {P : Finset 𝔸} {s : 𝔸}
    {T₁ : Tbl 𝔸 W Fml} {k₀ : Part 𝔸 W Fml} (h : OwnKind σ₂ P s T₁ k₀) :
    OwnKind (π • σ₂) (P.map π.toEmbedding) (π s) (π • T₁) (π • k₀) :=
  OwnKind.proof_smul π h

/-- A step of a thread of the rest, permuted. -/
theorem LzThr.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') :
    LzThr M sem E G Rs (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') :=
  LzThr.proof_smul hE hsem hRs hN hπ h

/-- The names that a step of a thread of the rest names as made are among those known after it. -/
theorem LzThr.known (hW : NomSepAlg.W1 𝔸 W) {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} (h : LzThr M sem E G Rs x B N l x') : B ⊆ N :=
  LzThr.proof_known hW h

/-- The label of a step of a thread of the rest makes no entry. -/
theorem LzThr.made_eq {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') : l.made = ∅ :=
  LzThr.proof_made_eq h

/-- The stand-ins after a step of a thread of the rest are those before and those named as made. -/
theorem LzThr.grow {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') : x'.wait ⊆ x.wait ∪ B :=
  LzThr.proof_grow h

/-- A step of a thread of the rest invents no name. -/
theorem LzThr.made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (hx : Supports (↑s : Set 𝔸) x) (h : LzThr M sem E G Rs x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  LzThr.proof_made hW hM hI hN hGs hx h

/-- A private copy that is put, permuted. -/
theorem LzPub.smul (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E x l x') :
    LzPub sem E (π • x) (π • l) (π • x') :=
  LzPub.proof_smul hN hπ h

/-- A private copy that is put invents no name. -/
theorem LzPub.made (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (hx : Supports (↑s : Set 𝔸) x) (h : LzPub sem E x l x') :
    Supports (↑s : Set 𝔸) x' ∧ Supports (↑s : Set 𝔸) l :=
  LzPub.proof_made hW hN hGs hx h

end Lazy

/-- **The rest layer has names**, if `E` has, and the permutations that fix them keep `Rs` and `F`, and
`hid` is equivariant under them. -/
theorem Env.Named.rest (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
    {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hhid : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, hid (π • q) = (hid q).map π.toEmbedding) :
    (Env.rest M sem E G hid Rs F).Named G :=
  Env.Named.proof_rest hW hM hE hI hsem hRs hN hF hhid

/-- **The lazy environment has names**, if `E` has, and the permutations that fix them keep `Rs` and
`F`, and `hid` is equivariant under them.  Nothing is asked of the names of the trees of `Rs`: the move that takes a result asks it. -/
theorem Env.Named.lazy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
    {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hhid : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, hid (π • q) = (hid q).map π.toEmbedding) :
    (Env.lazy M sem E G hid Rs F).Named G :=
  Env.Named.proof_lazy hW hM hE hI hsem hRs hN hF hhid

section Conf

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

/-- **The rest layer is confined to its stand-ins that are not bound.** -/
theorem Env.Conf.rest :
    (Env.rest M sem E G hid Rs F).Conf fun x : LzSt 𝔸 S W Fml Y E.Q => x.wait :=
  Env.Conf.proof_rest

/-- **The lazy environment is confined to its stand-ins that are not bound**: no label of a move of it
names one, and one that is new was made by the move.  At a middle state they are those of the state
after. -/
theorem Env.Conf.lazy :
    (Env.lazy M sem E G hid Rs F).Conf
      (Sum.elim (fun x : LzSt 𝔸 S W Fml Y E.Q => x.wait)
        fun x : LzSt 𝔸 S W Fml Y E.Q × Part 𝔸 W Fml => x.1.wait) :=
  Env.Conf.proof_lazy

/-- The part that the rest layer shows with no thread of the rest is the part of `E`. -/
theorem rest_part_start (q : E.Q) (sn : Finset 𝔸) :
    (Env.rest M sem E G hid Rs F).part (LzSt.start S Y (E.part q) q sn) = E.part q :=
  proof_rest_part_start q sn

end Conf

end SSA.V2a3fbcd1.SC.Pool
