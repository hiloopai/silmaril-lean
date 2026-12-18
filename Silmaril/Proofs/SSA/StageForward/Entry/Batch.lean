module

public import Silmaril.SSA.StageForward.Entry.Singleton.Thms
import Silmaril.SSA.StageReader.Batch.Thms
import Silmaril.SSA.StageForward.Batch.Thms

/-! Apply initialization at a positive width.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (LzSt)
open SSA.SC.Pool (LibSt)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (PreStart)
open SSA.SC.Pool.Env (liberal)
open SSA.Vf590ad4c.SC.Pool (S4Inv)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {fz : Y ⊕ X → Y}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

/-- Every positive batch starts with the original stage relation. -/
theorem batches (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    {n : ℕ} (pos : 0 < n) :
    let J := Machine.namesPost J₀
    let R := StageLink.Rs G J c τ
    let g := (liberal M sem E (fun _ => False)).part o
    let x := LzSt.start S Y g o D
    let orig := Cfg.one T t (Tree.rounds c n a) p tk
    let read := Cfg.one T t (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p tk
    PreStart M sem E G R (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D →
    Fits sem (Cfg.one T t (c a) p tk) g →
    S4Inv M sem E own G R (fun _ => False) (StageLink.Jr G J) J (Tree.rounds c n)
      (Tree.rounds b n) τ sd 1 [] x (D, orig, (x.pool, g, o)) (D, read, .inl x) := by
  intro J R g x orig read pre fit
  have ready := StageReader.pre_rounds pos pre (h.hcs'.mono (Finset.coe_subset.mpr sdG))
  have pair := initial (T := T) (tk := tk) (t := t) (o := o) (own := own)
    (unif_rounds h n) sdG hJ named ha mem
  dsimp only at pair
  rw [StageLink.Rs.rounds pos] at pair
  obtain ⟨w, hw⟩ := fit
  exact pair ready ⟨w, fitsAt_one_cast hw⟩

end SSA.Pool.StageForward.Entry.Proofs
