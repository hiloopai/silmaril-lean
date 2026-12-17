module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazy.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Infinite 𝔸] in
/-- The part shown, permuted. -/
theorem LzSt.shown_smul {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) : (LzSt.shown (π • x)) = π • (LzSt.shown x) :=
  LzSt.proof_shown_smul π x

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- With no thread of the rest, no entry and no token parked, the part shown is the product. -/
theorem LzSt.shown_start {Q : Type u} (g : Part 𝔸 W Fml) (q : Q) (sn : Finset 𝔸) :
    (LzSt.shown (LzSt.start S Y g q sn)) = g :=
  LzSt.proof_shown_start g q sn

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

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

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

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

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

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

end

end SSA.Ve2a996fe.SC.Pool
