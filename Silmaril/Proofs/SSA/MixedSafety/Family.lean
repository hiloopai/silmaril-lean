module

public import Silmaril.SSA.MixedSafety.Family.Defs
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Defs
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSafety

open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.RAV SSA.Nom SSA.SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M F I : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 F]
  (El : I → Type) [∀ i, Nominal 𝔸 (El i)] (W : Type) [NomSepAlg 𝔸 W]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem each_clause (E : XFam 𝔸 S M F)
    (P : ∀ k, XCl 𝔸 (ghostSig 𝔸 S El W) M F k → Prop)
    (h : ∀ k C, E k = some C → P (.inl k) (liftClause El W C)) :
    ∀ k C, ghostFamily El W E k = some C → P k C := by
  rintro (k | g) C he
  · obtain ⟨C₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp he
    exact h k C₀ h₀
  · cases he

theorem ghostFamily_equiv {E : XFam 𝔸 S M F} (h : E.Equiv) :
    (ghostFamily El W E).Equiv :=
  each_clause El W E (fun _ C => C.Equiv) (fun k C hc => h k C hc)

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem ghostFamily_names {E : XFam 𝔸 S M F} (h : E.Names) :
    (ghostFamily El W E).Names :=
  each_clause El W E (fun _ C => C.Names) (fun k C hc => h k C hc)

theorem ghostFamily_forget {E : XFam 𝔸 S M F} (h : E.Forget) :
    (ghostFamily El W E).Forget :=
  each_clause El W E (fun _ C => C.Forget) (fun k C hc => h k C hc)

variable {X : Type} [Nominal 𝔸 X] {N : Machine 𝔸 (S.withView 𝔸) M}
  {sem : RSem 𝔸 M F} {E : XFam 𝔸 S M F}
  {Q : RPostQ 𝔸 M F X} {Z : RPostS 𝔸 M F} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 M F} {k : S.Kind} {v : S.Arg k}
  {d : S.Ret k → SSA.Tree (thrSigF 𝔸 F S).R X}

/-- The ordinary clause in the extended relation. This includes ghost
nodes and leaves the continuation free to execute atomic instructions. -/
theorem base_iff (hk : E k = none) :
    RSafeX N sem E Q Z D V (SSA.Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) d) p ↔
      Supports (↑D : Set 𝔸) (SSA.Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) d : SSA.Tree (thrSigF 𝔸 F S).R X) ∧
      supp (𝔸 := 𝔸) V ⊆ D ∧
      ∀ g m, Join p.1 g m → N.step ⟨k, (v, V)⟩ m ≠ none ∧
        ∀ B b V' m', N.ActStep ⟨k, (v, V)⟩ m B (b, V') m' → Disjoint B D →
          ∃ t, Join t g m' ∧
            RSafeX N sem E Q Z (D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × M))
              V' (d b) (t, p.2) := by
  have old : XOld E (SSA.Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) d) := by
    intro k' v' d' he
    cases Tree.node_act_inj he
    exact hk
  constructor
  · exact fun h => ⟨h.supports, h.supp_view, (h.unfold.old old).base k v d rfl⟩
  · rintro ⟨ht, hV, hb⟩
    apply RSafeX.fold
    refine RSafeXF.of_old ?_ old
    constructor
    · exact ht
    · exact hV
    · exact fun x h => (Tree.ret_ne_node x _ _ h.symm).elim
    · intro _ h
      exact (Sum.inl_ne_inr (ActSig.Act.mk.inj (Tree.node_act_inj h)).1).elim
    · intro k' v' d' he
      cases Tree.node_act_inj he
      cases Tree.node_inj he
      exact hb
    all_goals
      first | intro _ _ _ h | intro _ _ h
      exact (Sum.inl_ne_inr (ActSig.Act.mk.inj (Tree.node_act_inj h)).1).elim

end Silmaril.Proofs.SSA.MixedSafety
