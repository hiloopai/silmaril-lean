module

public import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Support the pool, product and observer state, and cover the waiting set, private keys and both sides
of every recorded binding. -/
theorem LzSt.supports_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y Q} :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.pool ∧ Supports (↑s : Set 𝔸) x.prod ∧
      Supports (↑s : Set 𝔸) x.env ∧ x.wait ⊆ s ∧ x.priv ⊆ s ∧
      ∀ b ∈ x.bound, b.1 ∈ s ∧ b.2 ∈ s :=
  LzSt.proof_supports_iff

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- Transport an update on selected keys through a permutation. -/
theorem FMap.smul_mapOn {β : Type*} [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) (m : FMap 𝔸 β)
    (P : Finset 𝔸) (f f' : β → β) (hf : ∀ c, π • f c = f' (π • c)) :
    π • m.mapOn P f = (π • m).mapOn (P.map π.toEmbedding) f' :=
  FMap.proof_smul_mapOn π m P f f' hf

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- Selecting no keys leaves the map unchanged. -/
theorem FMap.mapOn_empty {β : Type*} (m : FMap 𝔸 β) (f : β → β) : m.mapOn ∅ f = m :=
  FMap.proof_mapOn_empty m f

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- Marking a set of lock cells commutes with renaming. -/
theorem markHeld_smul (π : FinPerm 𝔸) (H : Finset 𝔸) (g : Part 𝔸 W Fml) :
    π • markHeld H g = markHeld (H.map π.toEmbedding) (π • g) :=
  proof_markHeld_smul π H g

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- Marking no lock cells preserves the part. -/
theorem markHeld_empty (g : Part 𝔸 W Fml) : markHeld ∅ g = g :=
  proof_markHeld_empty g

omit [Infinite 𝔸] in
/-- Showing the part commutes with renaming. -/
theorem LzSt.shown_smul {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) : (π • x).shown = π • x.shown :=
  LzSt.proof_shown_smul π x

variable {M : Machine 𝔸 S W}

section Lazy

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

omit [Infinite 𝔸] in
/-- Evaluate a swap followed by a permutation using the swapped images. -/
theorem FinPerm.apply_swap (π : FinPerm 𝔸) (w u a : 𝔸) :
    π (FinPerm.swap w u a) = FinPerm.swap (π w) (π u) (π a) :=
  FinPerm.proof_apply_swap π w u a

omit [Infinite 𝔸] in
/-- Move a permutation past a swap by renaming both endpoints. -/
theorem FinPerm.mul_swap_conj (π : FinPerm 𝔸) (w u : 𝔸) :
    π * FinPerm.swap w u = FinPerm.swap (π w) (π u) * π :=
  FinPerm.proof_mul_swap_conj π w u

omit [Infinite 𝔸] in
/-- Binding commutes with renaming of the state and the two endpoints. -/
theorem LzSt.bind_smul (π : FinPerm 𝔸) (w u : 𝔸) (x : LzSt 𝔸 S W Fml Y E.Q) :
    π • x.bind w u = (π • x).bind (π w) (π u) :=
  LzSt.proof_bind_smul π w u x

omit [Infinite 𝔸] in
/-- Binding a waiting name to a name outside the waiting set erases exactly the former. -/
theorem LzSt.bind_wait {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q} (hw : w ∈ x.wait)
    (hu : u ∉ x.wait) : (x.bind w u).wait = x.wait.erase w :=
  LzSt.proof_bind_wait hw hu

omit [Infinite 𝔸] in
/-- Binding a waiting name can only shrink the waiting set. -/
theorem LzSt.bind_wait_subset {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q} (hw : w ∈ x.wait) :
    (x.bind w u).wait ⊆ x.wait :=
  LzSt.proof_bind_wait_subset hw

/-- A support containing both endpoints still supports the bound state. -/
theorem LzSt.supports_bind {s : Finset 𝔸} {w u : 𝔸} {x : LzSt 𝔸 S W Fml Y E.Q}
    (hx : Supports (↑s : Set 𝔸) x) (hw : w ∈ s) (hu : u ∈ s) :
    Supports (↑s : Set 𝔸) (x.bind w u) :=
  LzSt.proof_supports_bind hx hw hu

/-- Rename a chain of bindings and its label together. -/
theorem LzBd.smul (π : FinPerm 𝔸) {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) : LzBd (π • x) (π • l) (π • y) :=
  LzBd.proof_smul π h

/-- A binding uses a non-quiet label. Adding the names it gives to a support suffices for the bound
state. -/
theorem LzBd.made {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) :
    l ≠ .quiet ∧ ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ l.given) : Set 𝔸) y :=
  LzBd.proof_made h

/-- The binding label avoids the initial waiting set, which contains the final waiting set. -/
theorem LzBd.conf {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) :
    Disjoint l.names x.wait ∧ y.wait ⊆ x.wait :=
  LzBd.proof_conf h

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
/-- Renaming preserves extensions by a private copy. -/
theorem PrivExt.smul (π : FinPerm 𝔸) {T T' : Tbl 𝔸 W Fml} (h : PrivExt T T') :
    PrivExt (π • T) (π • T') :=
  PrivExt.proof_smul π h

/-- Transport a step of the rest through a permutation fixing G. -/
theorem LzThr.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') :
    LzThr M sem E G Rs (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') :=
  LzThr.proof_smul hE hsem hRs hN hπ h

/-- Fresh names of a rest step belong to its learned set. -/
theorem LzThr.known (hW : NomSepAlg.W1 𝔸 W) {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} (h : LzThr M sem E G Rs x B N l x') : B ⊆ N :=
  LzThr.proof_known hW h

/-- The label of a rest step creates no outside entry. -/
theorem LzThr.made_eq {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') : l.made = ∅ :=
  LzThr.proof_made_eq h

/-- Only freshly made names can enter the waiting set. -/
theorem LzThr.grow {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E G Rs x B N l x') : x'.wait ⊆ x.wait ∪ B :=
  LzThr.proof_grow h

/-- Bound the support of the new state and label using the previous support, made names and names given
by the pool. -/
theorem LzThr.made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (hx : Supports (↑s : Set 𝔸) x) (h : LzThr M sem E G Rs x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  LzThr.proof_made hW hM hI hN hGs hx h

/-- Transport a publication through a permutation fixing G. -/
theorem LzPub.smul (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E x l x') :
    LzPub sem E (π • x) (π • l) (π • x') :=
  LzPub.proof_smul hN hπ h

/-- A publication respects the support bound for a named move. -/
theorem LzPub.made (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (hx : Supports (↑s : Set 𝔸) x) (h : LzPub sem E x l x') :
    Supports (↑s : Set 𝔸) x' ∧ Supports (↑s : Set 𝔸) l :=
  LzPub.proof_made hW hN hGs hx h

end Lazy

/-- The rest layer is named when the observer, machine, formulas, resumption relation and marking
predicate satisfy the stated laws. -/
theorem Env.Named.rest (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.rest M sem E G Rs F).Named G :=
  Env.Named.proof_rest hW hM hE hI hsem hRs hN hF

/-- Late binding preserves naming of the rest layer under the same laws. -/
theorem Env.Named.lazy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.lazy M sem E G Rs F).Named G :=
  Env.Named.proof_lazy hW hM hE hI hsem hRs hN hF

section Conf

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

/-- The rest layer confines its waiting set by construction. -/
theorem Env.Conf.rest :
    (Env.rest M sem E G Rs F).Conf fun x : LzSt 𝔸 S W Fml Y E.Q => x.wait :=
  Env.Conf.proof_rest

/-- Both ordinary and middle states of the lazy environment confine the waiting set of their stored rest
state. -/
theorem Env.Conf.lazy :
    (Env.lazy M sem E G Rs F).Conf
      (Sum.elim (fun x : LzSt 𝔸 S W Fml Y E.Q => x.wait)
        fun x : LzSt 𝔸 S W Fml Y E.Q × Part 𝔸 W Fml => x.1.wait) :=
  Env.Conf.proof_lazy

/-- Initially the rest layer shows exactly the underlying observer part. -/
theorem rest_part_start (q : E.Q) :
    (Env.rest M sem E G Rs F).part (LzSt.start S Y (E.part q) q) = E.part q :=
  proof_rest_part_start q

end Conf

end SC.Pool

end SSA

namespace SSA.Pool.Env.Named
export _root_.SSA.SC.Pool.Env.Named (rest lazy)
end SSA.Pool.Env.Named
