module

public import Silmaril.SSA.RoundSides.Run.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms

/-! Result ownership on valid runs in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {s t : State S E} {es : List (Event A W F X × State S E)}
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F} {T : Tbl A W F} {a : A}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem tick_guard {e : Event A W F X} (h : Tick M sem E s e t)
    (out : s.2.1.out.dom ⊆ D₀) (sep : m.Separate D₀) : Guard sem false m s.2.1 e t.2.1 := by
  cases h with
  | thread => simp [Guard]
  | observer _ _ mv _ _ =>
    intro _ b x p Q eq own _
    cases mv with
    | quiet | node => cases eq
    | cont he _ _ =>
      have same := (MvLbl.cont.inj eq).1
      subst b
      exact (Finset.disjoint_left.mp sep.initialIn (out (FMap.mem_dom_of_eq_some he)) own).elim

theorem old_results (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : FixedKeys sem)
    (h : Maintained sem E D₀ false m s) (path : Path M sem E s es t)
    (out : ∀ v, (sys M sem E).Reach s v → v.2.1.out.dom ⊆ D₀) :
    Admissible sem false m s es := by
  induction path generalizing m with
  | nil => exact trivial
  | cons tick _ ih =>
    have guard := tick_guard tick (out _ (.refl _)) h.separated.disjoint
    have next := (advance_ok hW named (fun _ => fixed) h tick guard).2
    exact ⟨guard, ih next (fun _ run => out _ (Relation.ReflTransGen.head (tr_iff.mpr ⟨_, tick⟩) run))⟩

theorem valid_round (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : FixedKeys sem)
    (valid : ValidRuns M sem Post Sp D₀ c p) (sub : D₀ ⊆ D)
    (st : Start E D T a p o q) (stop : StopOk sem Sp o) (fit : Fits sem (Cfg.one T a c p o) (E.part q))
    (path : Path M sem E (D, Cfg.one T a c p o, q) es t) :
    Maintained sem E D false (track (Sides.start {a}) es) t := by
  have kn := st.known (valid.sup.mono (Finset.coe_subset.mpr sub))
  have h := initial (sem := sem) (sym := false) kn (Finset.singleton_subset_iff.mpr st.id)
  refine (along hW named (fun _ => fixed) h path (old_results hW named fixed h path ?_)).2
  rintro ⟨K, τ, u⟩ run b hb
  obtain ⟨⟨x, r⟩, hr⟩ := FMap.mem_dom_iff.mp hb
  obtain ⟨rfl, _⟩ := (valid.runs E D q a T o sub st stop fit K τ u run).out _ _ _ hr
  exact st.id

end SSA.Pool.RoundSides.Proofs
