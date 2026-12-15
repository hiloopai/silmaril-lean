module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Div.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Trees whose only outcome is `⊥`, and read-only prefixes (note 4.10; proof 6.2)

`out(c, w) = { ⊥ }` is kept by a continuation.  A read-only tree has that `out`, or one exit
`ν∅. (x, w)`; then a continuation runs from `w` at `x`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- `out(c, w) = { ⊥ }` -/
def DivOnly (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) : Prop :=
  ¬ M.Faults c w ∧ M.Diverges c w ∧ ∀ o, ¬ M.ExitsTo c w o

theorem DivOnly.out_eq {c : Tree S.R X} {c' : Tree S.R X} {w w' : W} (h : M.DivOnly c w)
    (h' : M.DivOnly c' w') : M.out c w = M.out c' w' :=
  out_eq_iff'.2 ⟨⟨fun hf => (h.1 hf).elim, fun hf => (h'.1 hf).elim⟩, fun _ =>
    ⟨fun o => ⟨fun ho => (h.2.2 o ho).elim, fun ho => (h'.2.2 o ho).elim⟩,
      ⟨fun _ => h'.2.1, fun _ => h.2.1⟩⟩⟩

end Machine

end SSA
