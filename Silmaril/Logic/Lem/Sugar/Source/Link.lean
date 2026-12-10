module

public import Silmaril.Logic.Lem.Sugar.Source.Thms
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Use a file linker's recursive child checker in pattern scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source
open Core Pattern

variable (w : Elaboration.World) (ns : Elaboration.Namespace) (ps : List String)

/-- All locals, including shadowed slots, are retained in nearest-first order. -/
def childAt (ls : List String) {d : Nat} (Γ : Ctx ps.length d) (src : Surface.Expr)
    (a : Ty ps.length) (t : Term w.frag Γ a) : Prop :=
  ∃ (Δ : Ctx ps.length ls.length) (v : Elaboration.Checked w ns ps ls Δ src.val a),
    HEq Δ Γ ∧ HEq v.term t

def linkedChild : Child w.frag ps.length :=
  fun l => childAt w ns ps (l.map Prod.fst) l.ctx

/-- The callback can be partially applied `Elaboration.synth` or the enclosing
dispatcher's recursive callback. It must supply a lowering derivation. -/
def linkedRecur (go : (ls : List String) → (Γ : Ctx ps.length ls.length) →
    (src : Surface.Expr) → Option (Ty ps.length) →
    Result (Elaboration.Synth w ns ps ls Γ src.val)) : Recur (linkedChild w ns ps) :=
  fun l src hint =>
    let names := l.map Prod.fst
    let run : (d : Nat) → names.length = d → (Γ : Ctx ps.length d) →
        Result (Σ a, {t : Term w.frag Γ a // childAt w ns ps names Γ src a t}) :=
      fun d h => match d, h with
      | _, rfl => fun Γ => do
        let ⟨a, v⟩ ← go names Γ src hint
        return ⟨a, v.term, Γ, v, .refl _, .refl _⟩
    run l.length (List.length_map ..) l.ctx

end Silmaril.Logic.Lem.Sugar.Source
