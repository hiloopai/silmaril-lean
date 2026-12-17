module

public import Silmaril.SSA.KrishnaswamiPoolColours.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolColoursAdv.lean
   Revision c93ed2c83d55637022dc372f55ffaeef75a74928. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

/-- **The rounds begin.**  `Adv M sem E c t u L L'`: at the state `u`, `L'` is the list `L` of the readings after
finitely many times the next round has begun (`snoc`), and then perhaps the loop has ended (`fin`).  Each
time the last reading, in which `t` is at `ret`, does its `ret` and its `cont`: the two transitions are
data.  At `snoc` the round of the result is one more entry, at its start. -/
inductive Colours.Adv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (t : 𝔸)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) :
    List (Rd 𝔸 S W Fml Y A E.Q) → List (Rd 𝔸 S W Fml Y A E.Q) → Prop
  | refl (L : List (Rd 𝔸 S W Fml Y A E.Q)) : Colours.Adv M sem E c t u L L
  | snoc {L L'' : List (Rd 𝔸 S W Fml Y A E.Q)} {e : Rd 𝔸 S W Fml Y A E.Q} {x' : A}
      {p' g₁' g₂ : Part 𝔸 W Fml} :
      e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p') →
      (W3r M sem E (Tree.go c)).a e.2
        (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inr x') p', e.2.2.2) →
      (W3r M sem E (Tree.go c)).b (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inr x') p', e.2.2.2)
        (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inr x')) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2)) →
      Colours.Adv M sem E c t u
        (L ++ [(e.1, (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inr x')) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2))),
          (⟨u.1, u.2.1.toTbl, x', p', u.2.1.tok.val t, (u.2.1.sansD16 t, g₂, u.2.2)⟩,
            (u.1, Cfg.one u.2.1.toTbl t (c x') p' (u.2.1.tok.val t), (u.2.1.sansD16 t, g₂, u.2.2)))])
        L'' →
      Colours.Adv M sem E c t u (L ++ [e]) L''
  | fin {L : List (Rd 𝔸 S W Fml Y A E.Q)} {e : Rd 𝔸 S W Fml Y A E.Q} {y : Y}
      {p' g₁' : Part 𝔸 W Fml} :
      e.2.2.1.pool.val t = some (Tree.ret (Sum.inl y), p') →
      (W3r M sem E (Tree.go c)).a e.2
        (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inl y) p', e.2.2.2) →
      (W3r M sem E (Tree.go c)).b (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inl y) p', e.2.2.2)
        (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inl y)) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2)) →
      Colours.Adv M sem E c t u (L ++ [e])
        (L ++ [(e.1, (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inl y)) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2)))])

end SC.Pool

end SSA
