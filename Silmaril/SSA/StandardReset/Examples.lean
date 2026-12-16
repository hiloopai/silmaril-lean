module

public import Silmaril.SSA.StandardReset.Thms
public import Silmaril.SSA.ResetReflection.Thms

/-! Clients of the M9 obstruction for Neel Krishnaswami's standard heap. -/

public section
open SSA SSA.Nom SSA.Ref SSA.StandardReset SSA.ResetSimulation Silmaril.SSA.FixIgnores

/-- Failure persists when both derivable typings and semantic equality are premises. -/
example : ¬ (∀ Q : Assn I (U :: ctx), Silmaril.SSA.FixIgnores.Precise Q →
    Der (Std.specs ℕ) E (.lab .part K (hv Q (remove Q .stoup)) (inv .emp Q)) →
    Der (Std.specs ℕ) E (.lab .part K (remove Q .stoup) (inv .emp Q)) →
    EqLab K (hv Q (remove Q .stoup)) (remove Q .stoup) (inv .emp Q) →
    Der (Std.specs ℕ) E (.eqLab K (hv Q (remove Q .stoup)) (remove Q .stoup) (inv .emp Q))) :=
  fun rule => separation.2 (rule triangle precise defined.1 defined.2 separation.1)

/-- Allow a different loop state, including extra label arguments. -/
example {l : sig.LTy} {L N : LTyR I ctx l} {u : RTm I ctx l (.lab (.arr U))}
    {φ : Fx} (d : Der sg E (.lab .tot N u (M.set φ))) (det : φ.det) :
    ¬ Der sg E (.eqLab L u (hv triangle u) M) :=
  no_total_absorption (γ := sample) (x := .unit) d (π := .det) det
    (spread (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)) inhabited

/-- Even here the nominal model and the derivation test both accept
every defined instance of the loop rule with a derivable premise. -/
example {l k : sig.LTy} {L : LTyR I ctx l} {J : LTyR I ctx k}
    {t : RTm I ctx (.prod k (.arr U)) (.lab (.arr U))} {s : RTm I ctx l (.lab k)}
    (p : Der sg E (.eqLab (.prod J M) (onBack triangle t) (hv triangle (onBack triangle t)) M))
    (d : Der sg E (.lab .part L (.fix s t) M)) :
    EqLab L (.fix s t) (hv triangle (.fix s t)) M ∧
      Test (.eqLab L (.fix s t) (hv triangle (.fix s t)) M) :=
  ⟨ResetReflection.of_der Std.equivariant Std.noInvent Heap.w1 Std.w2 precise
    Std.specs_valid (fun _ _ _ _ h => h.elim) p d, cannot_separate precise p⟩
