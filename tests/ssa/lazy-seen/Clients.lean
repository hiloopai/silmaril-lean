module

import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy.Thms
import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms

/-! Independent clients of Neel Krishnaswami's §4.15 revision at 93091d3d.
See NOTICES/KrishnaswamiSSA. The historical header is imported first. -/

universe u

namespace SSA.V93091d3d.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml Y Z : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G B N : Finset 𝔸} {hid : E.Q → Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- The proposed hidden set is the free set of the liberal state. Its permutation law
is definitional. Confinement remains at wait, including in middle states. -/
theorem overLiberal (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent) (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r t, Rs z r t → Rs (π • z) (π • r) (π • t))
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.lazy M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q => q.free) Rs
      (fun _ => False)).Named G ∧
    (Env.lazy M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q => q.free) Rs
      (fun _ => False)).Conf (Sum.elim LzSt.wait fun x => x.1.wait) := by
  refine ⟨Env.Named.lazy (F := fun _ => False) hW hM hE hI hs hRs (SSA.SC.Pool.Env.Named.liberal hW hM hE hI hs hN hF)
    (fun _ _ _ h => h) ?_, Env.Conf.lazy⟩
  exact fun _ _ _ => rfl

variable {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} {mark : Bool}

/-- With the history covered by G, the two rest relations agree at the same G. -/
theorem sameFixedSet (h : x.seen ⊆ G) :
    (Env.rest M sem E G (fun _ => ∅) Rs F).move x B N l mark y ↔
      (SSA.SC.Pool.Env.rest M sem E G Rs F).move x.forget B N l mark y.forget ∧
      y.seen = x.seen ∪ B ∪ l.names := by
  rw [Env.rest_iff, Finset.union_eq_left.mpr h]

/-- Only an inherited move can name a hidden key. The restriction on wait still applies. -/
theorem hiddenInherited (bad : ¬ Disjoint l.names (hid x.env)) :
    (Env.rest M sem E G hid Rs F).move x B N l mark y ↔
      (∃ k, LRel NoRes l k ∧
        BsEnv sem E (x.pool, x.prod, x.env) B N k mark (y.pool, y.prod, y.env) ∧
        y.pool = x.pool ∧ y.wait = x.wait ∧ y.priv = x.priv ∧ y.bound = x.bound ∧
        y.seen = x.seen ∪ B ∪ l.names) ∧ Disjoint l.names x.wait ∧ Disjoint l.names y.wait := by
  constructor
  · rintro ⟨(⟨_, _, hh⟩ | ⟨_, _, _, _, hh⟩ | ok), hd⟩
    · exact (bad hh).elim
    · exact (bad hh).elim
    · exact ⟨ok, hd⟩
  · rintro ⟨ok, hd⟩
    exact ⟨.inr (.inr ok), hd⟩

/-- Even at a later binding in a chain, a target cannot occur on an earlier label. -/
theorem excludesEarlierLabel {a b : (Env.lazy M sem E G hid Rs F).Q}
    {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {k : MvLbl 𝔸 W Fml Z} {v : 𝔸}
    (h : (Env.lazy M sem E G hid Rs F).move a B N l mark b)
    (run : (sys M sem (Env.lazy M sem E G hid Rs F)).Reach (D, σ, b) (D', σ', .inl x))
    (links : LzBd x k y) (hv : v ∈ l.names) :
    ¬ ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) y ∧ v ∉ s := fun hf =>
  Env.fresh_after_move h run (.inr links) hf (Finset.mem_union_right _ hv)

end SSA.V93091d3d.SC.Pool.Clients
