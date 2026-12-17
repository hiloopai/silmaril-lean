module

public import Silmaril.SSA.RoundSidesCut.Defs

/-! Outbox ownership persists from the original start of a valid SC round. -/

public section

namespace SSA.Pool.RoundSides.Cut.Proofs

open Nom
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {D D₀ ids : Finset A} {m : Sides A} {s t : State S E} {es : List (Event A W F X × State S E)}

variable {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {T : Tbl A W F} {b : A} {c : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F} {q : E.Q}

theorem valid_cut (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (same : SC.Pool.TokSame sem)
    (valid : ValidRuns M sem Post Sp D₀ c p) (sub : D₀ ⊆ D)
    (st : Start E D T b p o q) (stop : StopOk sem Sp o) (fit : Fits sem (Cfg.one T b c p o) (E.part q))
    (cut : (sys M sem E).Reach (D, Cfg.one T b c p o, q) s)
    (sel : ids ⊆ s.1) (path : Path M sem E s es t) :
    Maintained sem E s.1 false (track (Sides.start ids) es) t := by
  have known := Known.reach hW cut (st.known (valid.sup.mono (Finset.coe_subset.mpr sub)))
  have first : Maintained sem E s.1 false (Sides.start ids) s := initial known sel
  have old : ∀ v, (sys M sem E).Reach s v → v.2.1.out.dom ⊆ s.1 := by
    rintro ⟨K, σ, u⟩ run a ha
    obtain ⟨⟨x, r⟩, hit⟩ := FMap.mem_dom_iff.mp ha
    obtain ⟨rfl, _⟩ := (valid.runs E D q b T o sub st stop fit K σ u (cut.trans run)).out _ _ _ hit
    exact reach_names cut st.id
  have guard := old_results hW named same first path old
  exact (along hW named (fun _ => same) first path guard).2

end SSA.Pool.RoundSides.Cut.Proofs
