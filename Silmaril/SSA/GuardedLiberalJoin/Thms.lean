module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Orphans
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Guard
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Retable
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Inherit
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Stable

/-! Guarded transfer of outside steps and inherited liberal moves.
Inner thread moves require a separate argument.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

universe u

namespace SSA.GuardedLiberalJoin

open Pool Nom SepAlg
open V6807f849.SC.Pool
open SC.Pool (stripTok LibSt)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

section Simulation

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {π : FinPerm 𝔸} {v v' : Source S E} {u : Target S E} {m : Cfg 𝔸 S W Fml X}
  {F : E.Q → Prop} {acc : Bool}
variable {good : Fml → Prop}

/-- Every outside step has a target step with the semantic guard preserved. -/
theorem step_reflectsEmpty (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G (ReflectsEmpty sem v.2.2.priv) π v u m)
    (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ π' u' m', (sys M sem E).step u u' ∧
      Guarded M sem E G (ReflectsEmpty sem v'.2.2.priv) π' v' u' m' :=
  Proofs.step_reflectsEmpty hW hE hI hsem hN h hs

/-- Either inherited branch has a target observer move with the same mark. -/
theorem inherited_reflectsEmpty
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G (ReflectsEmpty sem v.2.2.priv) π v u m)
    (hs : Inherited sem E v acc v') :
    ∃ π' u' m', (sys M sem E).move u acc u' ∧
      Guarded M sem E G (ReflectsEmpty sem v'.2.2.priv) π' v' u' m' :=
  Proofs.inherited_reflectsEmpty hsem hN h hs

/-- Token naming turns the proposed support test into the stable semantic guard. -/
theorem of_fresh (names : TokNamed sem)
    (h : Guarded M sem E G (Fresh (v.2.2.priv ∪ v.2.2.free)) π v u m) :
    Guarded M sem E G (ReflectsEmpty sem v.2.2.priv) π v u m :=
  Proofs.of_fresh names h

/-- Parametric step rule. Check the test also on public running entries
whose formula admits only empty parts. -/
theorem step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G good π v u m)
    (empty : ∀ a Q, a ∉ v.2.2.priv → RunningEmpty sem v.2.1.toTbl a Q → good Q)
    {F : E.Q → Prop} (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ π' u' m', (sys M sem E).step u u' ∧ Guarded M sem E G good π' v' u' m' :=
  Proofs.step hW hE hI hsem hN h empty hs

/-- Parametric move rule. The test must also rule out wholly hidden
nonempty payloads. The target move is constructed, including when a take is quiet outside. -/
theorem inherited
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G good π v u m)
    (safe : ∀ Q, good Q → ReflectsEmpty sem v.2.2.priv Q)
    (empty : ∀ a Q, a ∉ v.2.2.priv → RunningEmpty sem v.2.1.toTbl a Q → good Q)
    (hs : Inherited sem E v acc v') :
    ∃ π' u' m', (sys M sem E).move u acc u' ∧ Guarded M sem E G good π' v' u' m' :=
  Proofs.inherited hsem hN h safe empty hs

/-- Every inherited move belongs to the liberal system for any marking. -/
theorem inherited_move (F : E.Q → Prop) (h : Inherited sem E v acc v') :
    (sys M sem (SC.Pool.Env.liberal M sem E F)).move v acc v' :=
  Proofs.inherited_move F h

/-- Exhaustive branch split. The inner thread branch is outside the inherited theorem. -/
theorem move_cases (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).move v acc v') :
    Inherited sem E v acc v' ∨
      EMove sem (fun o => stripTok o.priv o.prod)
        (fun o B N l o' => SC.Pool.LbThr M sem E o B N l o' ∧ (acc = true → F o.env)) v v' :=
  Proofs.move_cases hs

/-- A step leaves the entire liberal observer state unchanged. -/
theorem step_masks (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    v'.2.2 = v.2.2 :=
  Proofs.step_masks hs

/-- At a public key the whole in each reading has exactly the same run token. -/
theorem public_run (j : LibJoin M sem E G π v u m) {zm z : Part 𝔸 W Fml} {a : 𝔸}
    (merged : BigJoin (m.part (E.part v.2.2.env)) m.slots zm)
    (shown : BigJoin (v.2.1.part (stripTok v.2.2.priv v.2.2.prod)) v.2.1.slots z)
    (ha : a ∉ v.2.2.priv) : zm.2.2.2.val a = z.2.2.2.val a :=
  Proofs.public_run j merged shown ha

/-- The empty-only exception still guarantees visibility under token naming. -/
theorem freshOrEmpty_visible {A : Finset 𝔸} {Q : Fml} (names : TokNamed sem)
    (h : FreshOrEmpty sem A Q) : Visible sem A Q :=
  Proofs.freshOrEmpty_visible names h

/-- Preserve the proposed support test with an exception for empty-only formulas. -/
theorem step_freshOrEmpty (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G (FreshOrEmpty sem (v.2.2.priv ∪ v.2.2.free)) π v u m)
    (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ π' u' m', (sys M sem E).step u u' ∧
      Guarded M sem E G (FreshOrEmpty sem (v'.2.2.priv ∪ v'.2.2.free)) π' v' u' m' :=
  Proofs.step_freshOrEmpty hW hE hI hsem hN h hs

/-- Token naming suffices for the same exception on inherited moves. -/
theorem inherited_freshOrEmpty
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (names : TokNamed sem)
    (h : Guarded M sem E G (FreshOrEmpty sem (v.2.2.priv ∪ v.2.2.free)) π v u m)
    (hs : Inherited sem E v acc v') :
    ∃ π' u' m', (sys M sem E).move u acc u' ∧
      Guarded M sem E G (FreshOrEmpty sem (v'.2.2.priv ∪ v'.2.2.free)) π' v' u' m' :=
  Proofs.inherited_freshOrEmpty hsem hN names h hs

/-- Exactly the extra separation of IDs beyond the mix and merged fit in the original relation. -/
theorem apart_iff (j : LibJoin M sem E G π v u m) :
    Disjoint (slotIds v.2.1) (slotIds v.2.2.pool) ↔
      Disjoint (v.2.1.pool.dom ∪ v.2.1.out.dom) v.2.2.pool.tok.dom ∧
      Disjoint v.2.1.tok.dom (v.2.2.pool.pool.dom ∪ v.2.2.pool.out.dom) :=
  Proofs.apart_iff j

end Simulation

variable {E : Pool.Env 𝔸 W Fml X} {v v' : Source S E} {acc : Bool}

/-- Neither inherited constructor changes the free or private set. -/
theorem inherited_masks (hs : Inherited sem E v acc v') :
    v'.2.2.free = v.2.2.free ∧ v'.2.2.priv = v.2.2.priv :=
  Proofs.inherited_masks hs

/-! ## Formula tests and the origin of orphans -/

section Tests

variable {A : Finset 𝔸} {Q : Fml}

omit [NomSepAlg 𝔸 W] in
/-- Under token naming, formula freshness guarantees full payload visibility. -/
theorem fresh_visible (names : TokNamed sem) (h : Fresh A Q) : Visible sem A Q :=
  Proofs.fresh_visible names h

/-- Preserving the full payload suffices to reflect emptiness. -/
theorem visible_reflectsEmpty (h : Visible sem A Q) : ReflectsEmpty sem A Q :=
  Proofs.visible_reflectsEmpty h

/-- Every payload of an empty-only formula survives stripping. -/
theorem visible_empty (empty : ∀ p ∈ sem Q, p = emp) : Visible sem A Q :=
  Proofs.visible_empty empty

/-- Reflection for a larger set of hidden keys suffices for a smaller one. -/
theorem reflectsEmpty_mono {P A : Finset 𝔸} {Q : Fml} (le : P ⊆ A) (h : ReflectsEmpty sem A Q) :
    ReflectsEmpty sem P Q :=
  Proofs.reflectsEmpty_mono le h

end Tests

variable {T : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml} {p g g' z z' : Part 𝔸 W Fml}
  {σ σ' : Cfg 𝔸 S W Fml X}

/-- An orphan after any move was already present with the same formula,
or its key had a running entry with an empty-only formula. -/
theorem orphan_move {lab : MvLbl 𝔸 W Fml X} (mv : Move sem σ g lab σ' g')
    (fit : FitsAt sem σ g z) (prod : BigJoin (σ'.part g') σ'.slots z')
    (o : Orphan σ'.toTbl z' a Q) : Orphan σ.toTbl z a Q ∨ RunningEmpty sem σ.toTbl a Q :=
  Proofs.orphan_move mv fit prod o

variable {Y Y' : Part 𝔸 W Fml}

/-- Given the resource equations of an entered stop, a stop at the missing
entry with the same residual part is possible exactly when the payload is empty. -/
theorem gone_iff (take : Join g (runTok W a Q) Y) (put : Join p Y' g)
    (he : T.th.val a = none) (hQ : p ∈ sem Q) :
    EAct sem T Y (.stop a p) T Y' ↔ p = emp :=
  Proofs.gone_iff take put he hQ

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

/-- The same origin dichotomy for every pool step, including fork and detach. -/
theorem orphan_step {B N : Finset 𝔸} {t : 𝔸} (st : Step M sem σ g t B N σ')
    (fit : FitsAt sem σ g z) (prod : BigJoin (σ'.part g) σ'.slots z')
    (o : Orphan σ'.toTbl z' a Q) : Orphan σ.toTbl z a Q ∨ RunningEmpty sem σ.toTbl a Q :=
  Proofs.orphan_step st fit prod o

end SSA.GuardedLiberalJoin
