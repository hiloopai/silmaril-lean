module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Thms
public import Silmaril.Logic.Lem.Library.Word.Symbols

/-! # The Coq projections in the pinned Word library -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement.Word
open Core Elaboration Library.Word Library.Numbers.FixedTypes

/-- Independent, global-free Core specifications of the three shapes.
For shifts the second formal is a natural number. -/
def projection {F : Fragment} (a : Ty 0) : (op : BitOp) → Elaboration.Body F ⟨0, op.ty a⟩
  | .neg => .lam (.var 0)
  | .logic _ => .lam (.lam (.var 0))
  | .shift _ => .lam (.lam (.var 1))

/-- Inputs witnessing failure of extensional equality. -/
private def probe {T : TypeModel} {a : Ty 0} (z u : Val Fin.elim0 a) (get : Val Fin.elim0 a → Nat) :
    (op : BitOp) → Val Fin.elim0 (op.ty a) → Nat
  | .neg, f => get (f z)
  | .logic .land, f => get (f z u)
  | .logic .lor, f | .logic .lxor, f => get (f u z)
  | .shift _, f => get (f u (1 : Nat))

variable {F : Fragment} (b : Backend) (P : Profile) (D : TypeModel) (M : @Model (P.types D) F)

theorem differs32 (op : BitOp) :
    @Term.value _ (P.types D) _ _ M (projection int32 op) Fin.elim0 ≠
      Symbol.meaning b P D (.int32 op) Fin.elim0 := by
  apply ne_of_apply_ne (@probe (P.types D) int32 (0 : BitVec 32) (1 : BitVec 32) BitVec.toNat op)
  cases op <;> (try cases ‹LogicOp›) <;> (try cases ‹Shift›) <;> exact of_decide_eq_true rfl

theorem differs64 (op : BitOp) :
    @Term.value _ (P.types D) _ _ M (projection int64 op) Fin.elim0 ≠
      Symbol.meaning b P D (.int64 op) Fin.elim0 := by
  apply ne_of_apply_ne (@probe (P.types D) int64 (0 : BitVec 64) (1 : BitVec 64) BitVec.toNat op)
  cases op <;> (try cases ‹LogicOp›) <;> (try cases ‹Shift›) <;> exact of_decide_eq_true rfl

/-- Refutation in the word model, after matching the complete scheme.
It does not assert how a Coq printer or execution engine behaves. -/
def Different {q : Scheme} (v : Elaboration.Body F q) (s : Symbol) : Prop :=
  ∃ e : q = s.scheme, ∀ b P D (M : @Model (P.types D) F),
    @Term.value _ (P.types D) _ _ M (e ▸ v : Elaboration.Body F s.scheme) ≠ Symbol.meaning b P D s

def compare? {q : Scheme} (v : Elaboration.Body F q) (s : Symbol) (u : Elaboration.Body F s.scheme)
    (ne : ∀ b P D (M : @Model (P.types D) F), @Term.value _ (P.types D) _ _ M u ≠ Symbol.meaning b P D s) :
    Option (PLift (Different v s)) :=
  letI := Library.Adapter.sameScheme
  if e : q = s.scheme then do
    let ⟨h⟩ ← Linker.compareBodies (e ▸ v) u
    return ⟨e, fun b P D M => (h _ M).trans_ne (ne b P D M)⟩
  else none

/-- Success identifies the Word primitive by key and refutes equality
of the actual privately lowered body with its prover interpretation. -/
def refute? {ss t path l id xs rhs} {d : CrossTarget.Spine t ss}
    (a : Replacement.Body d path l .coq .function id xs rhs) :
    Option {s : Symbol // s.key = a.key ∧ Different a.plain s} :=
  bitOps.findSome? fun op =>
    if k : (Symbol.int32 op).key = a.key then
      (compare? a.plain (.int32 op) (projection int32 op)
        (fun b P D M eq => differs32 b P D M op (congrFun eq Fin.elim0))).map fun h => ⟨_, k, h.down⟩
    else if k : (Symbol.int64 op).key = a.key then
      (compare? a.plain (.int64 op) (projection int64 op)
        (fun b P D M eq => differs64 b P D M op (congrFun eq Fin.elim0))).map fun h => ⟨_, k, h.down⟩
    else none

end Silmaril.Logic.Lem.Directives.Inactive.Replacement.Word
