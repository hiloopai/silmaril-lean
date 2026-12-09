module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallLowerPasses
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallLowerInv
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallLowerFunc

@[expose] public section

/-! # Proofs: production lowering of `lcAst fs`, from the per-function equations

* `bodyPlain_lcTcode`: every instruction of `lcTcode f` is a leaf (`local.get`, `local.set`,
  `const`, a binary operator or a direct `call`), so the post-pass reads no type reference and
  no `ref.func` in it.
* `lowerModule_lcAst_of`: inversion (`LCallLowerInv`), then the `MFn` driver
  (`LCallLowerPasses`) on `lcFns fs`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLowerPasses

/-- A leaf instruction of `lcTcode`. -/
def Leaf : Target.TInstr → Prop
  | .localGet _ | .localSet _ | .const _ | .binOp _ | .call _ => True
  | _ => False

theorem leaf_tcode {t : Silmaril.Wasm.IntType} {n : Nat} :
    ∀ (e : LCTree t n), ∀ i ∈ e.tcode, Leaf i
  | .local _, i, hi => by simp [LCTree.tcode] at hi; subst hi; trivial
  | .lit _, i, hi => by simp [LCTree.tcode] at hi; subst hi; trivial
  | .bin _ a b, i, hi => by
    simp only [LCTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact leaf_tcode a i hi
    · exact leaf_tcode b i hi
    · trivial
  | .call _ a b, i, hi => by
    simp only [LCTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact leaf_tcode a i hi
    · exact leaf_tcode b i hi
    · trivial

theorem leaf_lcTcode (f : LCFn) : ∀ i ∈ lcTcode f, Leaf i := by
  intro i hi
  simp only [lcTcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, -, hw | rfl⟩ | hi
  · exact leaf_tcode w.2 i hw
  · trivial
  · exact leaf_tcode f.e i hi

theorem preorder_leaf : ∀ l : List Target.TInstr, (∀ i ∈ l, Leaf i) → Target.preorderList l = l
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i (List.mem_cons_self ..)
    have ih := preorder_leaf l (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [Target.preorderList, ih]
    cases i <;> simp_all [Leaf, Target.Instr.preorder]

theorem bodyPlain_lcTcode (f : LCFn) : BodyPlain (lcTcode f) := by
  intro i hi
  rw [preorder_leaf _ (leaf_lcTcode f)] at hi
  have := leaf_lcTcode f i hi
  cases i <;> simp_all [Leaf, Lower.typeRefs]

theorem bodyPlain_trip (fs : List (String × LCFn)) (Ls : List KFnLocs) :
    ∀ y ∈ mTrip (lcFns fs) Ls, BodyPlain y.1.1.2.body := by
  intro y hy
  have h1 := List.fst_mem_of_mem_zipIdx (List.of_mem_zip hy).1
  simp only [lcFns, List.mem_map] at h1
  obtain ⟨q, -, hq⟩ := h1
  rw [← hq]
  exact bodyPlain_lcTcode q.2

/-- **Production lowering of `lcAst fs`**, from the per-function equations. -/
theorem lowerModule_lcAst_of (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hF : ∀ T0 T1 Ls, Ls.length = fs.length → LCBodiesOk fs Ls →
      ∀ y ∈ mTrip (lcFns fs) Ls, MFnLowers (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls)
        (kEnvAt (mK (lcFns fs)) T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2)
    (p : Module Loc) (hp : SameUpToLoc p (lcAst fs)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns fs)) := by
  obtain ⟨T0, T1, Ls, rfl, hlen, hok⟩ := LCallLowerInv.lcAstAt_of_sameUpToLoc fs hp
  have hnd' : ((lcFns fs).map Prod.fst).Nodup := by
    simpa [lcFns, Function.comp_def] using hnd
  exact lowerModule_at_of (lcFns fs) T0 T1 Ls (by simpa [lcFns] using hlen) hnd'
    (bodyPlain_trip fs Ls) (hF T0 T1 Ls hlen hok)

theorem trip_lcFns : ∀ (fs : List (String × LCFn)) (Ls : List KFnLocs) (k : Nat),
    ∀ y ∈ ((lcFns fs).zipIdx k).zip Ls, ∃ x ∈ fs.zip Ls,
      y.1.1.1 = x.1.1 ∧ y.1.1.2 = x.1.2.toM ∧ y.2 = x.2
  | [], _, _, y, hy => by simp [lcFns] at hy
  | _ :: _, [], _, y, hy => by simp at hy
  | q :: fs, L :: Ls, k, y, hy => by
    simp only [lcFns, List.map_cons, List.zipIdx_cons, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨(q, L), List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨x, hx, h⟩ := trip_lcFns fs Ls (k + 1) y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- **Production lowering of `lcAst fs`**, from the per-function body obligation. -/
theorem lowerModule_lcAst_of_task (fs : List (String × LCFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hT : Task.lcFnBodies fs) (p : Module Loc) (hp : SameUpToLoc p (lcAst fs)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns fs)) := by
  refine lowerModule_lcAst_of fs hnd (fun T0 T1 Ls hlen hok y hy => ?_) p hp
  obtain ⟨x, hx, h1, h2, h3⟩ := trip_lcFns fs Ls 0 y hy
  obtain ⟨typed, store, cs, st, hel, hcode, hcs, hst⟩ := hT T0 T1 Ls hlen hok x hx
  rw [h1, h2, h3]
  exact LCallLowerFunc.mFnLowers_of _ _ _ _ _ _
    (remap_kFieldCtxAt _ T0 T1 Ls) typed store cs st hel hcode hcs hst

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallLower
