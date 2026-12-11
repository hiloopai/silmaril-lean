module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Lowering
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression.Proofs
open Core Elaboration Adapter Reconstruction.Expression

variable {P : Prepared} {w : World} (C : Runtime P w) {n : Nat} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {ns : Namespace}
    {fs : Fields} {qs : Fin n → Site ps} {r : Row P.families ps.length}
    {base : Option (Operand qs ls Γ r.layout.self)} {j : r.layout.Slot}

theorem symbol (b : Layout P.families n) (x : String) {z : w.frag.Const b.sig}
    (h : w.lookup (b.key x) = some ⟨_, z⟩) : b.symbol C x = z := by
  simp [Layout.symbol, h]

variable (cs : ∀ i, (qs i).Code w.frag) (h : ∀ i, (qs i).Lowered w ns (cs i))

include h in
private theorem operand (x : Operand qs ls Γ a) :
    Lowers w ns ps ls Γ x.source.val a (x.child cs).2.erase := by
  have trans {u v : Site ps} (eq : u = v) (t : u.Code w.frag) (l : u.Lowered w ns t) :
      v.Lowered w ns (eq ▸ t) := by cases eq; exact l
  exact trans x.site (cs x.index) (h x.index)

include h in
private theorem slot (x : Slot r ns fs base j) : Runtime.Lowered w ns ps (x.input C cs).children := by
  cases x with
  | write k key rhs src =>
    apply Runtime.lowerOne (fs.get k).2 ⟨(rhs.child cs).2, ?_⟩
    rw [← src]
    exact operand cs h rhs
  | keep => simp [Runtime.Lowered, Slot.input, Input.children]

include h in
private theorem children (xs : Assignments r ns fs base) :
    Runtime.Lowered w ns ps (xs.inputs C cs).children := by
  simp only [Runtime.Lowered, Inputs.children, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨?_, fun j _ => slot C cs h (xs.slots j)⟩
  cases base with
  | none => exact fun _ h => (List.not_mem_nil h).elim
  | some x => exact Runtime.lowerOne x.source ⟨_, operand cs h x⟩

theorem licensed : Licensed w ns (X := Form P.families ns ps) (code C) (published C) := by
  intro q m sites tag ts ok sub
  cases tag with
  | ctor b x free resolved =>
    obtain ⟨z, found, _⟩ := ok
    exact .global (b.ref C x) free resolved (by unfold Layout.ref; rw [symbol C b x found]; exact found)
  | split e proj =>
    exact (C.checked _ _ (.split (e, ts 0) proj) (Runtime.lowerOne e ⟨ts 0, sub 0⟩)).lowers
  | get r j e key last =>
    let b := (r.installed C).branch
    exact (C.checked _ _ (Step.get (w := w.frame) (ps := ps) (r.installed C) j (e, ts 0) (b.get (C.use b) (ts 0) j) ⟨key, last⟩
      (fun δ ρ => b.selection (C.use b) δ ρ (ts 0) j)) (Runtime.lowerOne e ⟨ts 0, sub 0⟩)).lowers
  | record r base xs =>
    let ys := xs.inputs C ts
    have h := (C.checked _ _ (.record (r.installed C) ys _ (ys.observe (C.use _)))
      (children C ts sub xs)).lowers
    cases base <;> exact h

end Silmaril.Logic.Lem.Datatype.Source.Expression.Proofs
