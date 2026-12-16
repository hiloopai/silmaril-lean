module

public import Silmaril.SSA.Refinement.RunBind.PrivateNames.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms

/-! Every actual outbox entry in Neel Krishnaswami's SC model
is known. This permits consequence restricted to supported pairs. -/

public section

namespace SSA.Refinement.RunBind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c c' : Tree (thrSigF A F S).R X} {d : X → Tree (thrSigF A F S).R Y}
  {Post : Finset A → Set (Y × Part A W F)} {Sp : Finset A → Set (Part A W F)}

private theorem known_conseq (hw : NomSepAlg.W1 A W) {P Q : Finset A → Set (X × Part A W F)}
    (first : ValidRuns M sem P Sp D c p)
    (h : ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ P B → (x, r) ∈ Q B) :
    ValidRuns M sem Q Sp D c p := by
  refine ⟨first.sup, ?_⟩
  intro E _ K q t T o sub st tok fit B σ q' hr
  have ok := first.runs E K q t T o sub st tok fit B σ q' hr
  refine ⟨ok.nofault, ?_, ok.stop⟩
  intro i x r out
  have hn := Known.reach hw hr (st.known (first.sup.mono sub))
  obtain ⟨_, hx, hpart⟩ := Cfg.supports_out hn.pool out
  obtain ⟨ht, hp⟩ := ok.out i x r out
  exact ⟨ht, h B x r (sub.trans (reach_names hr)) hx hpart hp⟩

theorem indexed_iff (hw : NomSepAlg.W1 A W) :
    ValidRuns M sem (resumeAt M sem Post Sp d) Sp D c p ↔
      ∃ Mid, ValidRuns M sem Mid Sp D c p ∧
        ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
          ValidRuns M sem Post Sp B (d x) r :=
  ⟨fun first => ⟨_, first, fun _ _ _ _ _ _ h => h⟩,
    fun ⟨_, first, next⟩ => known_conseq hw first next⟩

theorem independent_iff (hw : NomSepAlg.W1 A W) :
    ValidRuns M sem (fun _ => uniformPost M sem Post Sp d D) Sp D c p ↔
      ∃ Mid, Outbox.Independent D Mid ∧ ValidRuns M sem Mid Sp D c p ∧
        ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
          ValidRuns M sem Post Sp B (d x) r := by
  constructor
  · intro first
    refine ⟨_, fun _ _ _ _ _ h => h, first, ?_⟩
    intro B x r sub hx hr h
    exact ValidRuns.mono h (Finset.union_subset (Finset.union_subset sub hx) hr)
  · rintro ⟨Mid, independent, first, next⟩
    apply known_conseq hw first
    intro B x r sub hx hr h
    let K := D ∪ supp x ∪ supp r
    have eq : D ∪ supp (x, r) = K := by simp only [K, supp_prod, Finset.union_assoc]
    have included : D ∪ supp (x, r) ⊆ B :=
      eq.symm ▸ Finset.union_subset (Finset.union_subset sub hx) hr
    exact next K x r (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
      (independent B K _ included eq.subset h)

end SSA.Refinement.RunBind.Proofs
