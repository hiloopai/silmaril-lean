module

public import Silmaril.SSA.PoolTraces.Defs

/-! Exact finite traces for Neel Krishnaswami's *ssa-v2*, concurrent model §5.10.
An event retains both endpoints and the names made by the environment. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.History

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The part before and after the move is determined by the corresponding state.
The additional set of names learned is internal to the witness of the step. -/
structure Event (E : Env 𝔸 W Fml X) where
  src : E.Q
  made : Finset 𝔸
  label : MvLbl 𝔸 W Fml X
  mark : Bool
  dst : E.Q

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)

/-- A run along the displayed word, in chronological order. Pool steps leave
the word alone. Every environment step must agree literally with its event. -/
inductive Along : List (Event E) → (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) →
    (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) → Prop
  | refl (s) : Along [] s s
  | step {w s t v} : Along w s t → (sys M sem E).step t v → Along w s v
  | move {w s t v} (e : Event E) :
      Along w s t →
      EMove sem E.part (fun q B N l q' =>
        E.move q B N l e.mark q' ∧ e = ⟨q, B, l, e.mark, q'⟩) t v →
      Along (w ++ [e]) s v

/-- The three observations after a given finite word. The final known set can
differ, and only successful termination fixes the final pool. -/
structure FiniteInclusion (D : Finset 𝔸) (σ τ : Cfg 𝔸 S W Fml X) (q : E.Q) : Prop where
  ends : ∀ w D' σ' q', Along M sem E w (D, σ, q) (D', σ', q') → σ'.pool.dom = ∅ →
    ∃ D'', Along M sem E w (D, τ, q) (D'', σ', q')
  covers : ∀ w D' σ' q', Along M sem E w (D, σ, q) (D', σ', q') →
    ∃ D'' τ', Along M sem E w (D, τ, q) (D'', τ', q')
  divAt : ∀ w D' σ' q', Along M sem E w (D, σ, q) (D', σ', q') →
    (sys M sem E).Div (D', σ', q') →
    ∃ D'' τ', Along M sem E w (D, τ, q) (D'', τ', q') ∧ (sys M sem E).Div (D'', τ', q')

/-- Test finite words literally and infinite marked words up to the
renamings of `PoolTraces.Read`. -/
def Shows (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
    (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q →
    StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    FiniteInclusion M sem E D (Cfg.one T t c p o) (Cfg.one T t c' p o) q ∧
      ∀ (w : List (Letter E)) f,
        Infs M sem (along D (some f : Tail E)) D (Cfg.one T t c p o) ⟨q, w, 0⟩ →
        Infs M sem (along D (some f : Tail E)) D (Cfg.one T t c' p o) ⟨q, w, 0⟩

/-- Both safety obligations together with the finite and infinite trace tests. -/
def Ordered (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  M.SafeD sem (fun _ => Set.univ) Sp s c p ∧ M.SafeD sem (fun _ => Set.univ) Sp s c' p ∧
    Shows M sem Sp s c c' p

end SSA.Pool.PoolTraces.History
