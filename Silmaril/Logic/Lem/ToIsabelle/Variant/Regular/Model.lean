module

public import Silmaril.Logic.Lem.ToIsabelle.Institution
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Thms

/-! # The Isabelle table induced by a regular datatype

The constructor and the other six Core methods are determined by
the target's disjoint sum decomposition. A projection on the wrong
tag uses Core's chosen point. No HOL selector law on a miss is implied.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Regular

open Datatype Core
variable {H : Header} {G : Group H} {D : TypeModel} (h : G.Realizes D)

section
variable {ν : Sizes H.lengths} {δ : TyEnv H.params} {V : H.Atom → Type}
  (e : ∀ a, H.values D ν δ a ≃ V a) (i : H.Index)

/-- Move the native tag and fields into the frame's carrier convention. -/
def decomposition : Val δ (H.self ν i) ≃ Σ c : G.Tag i, Curried.Args δ (G.args ν i c) :=
  (coordinates h e (.member i)).trans ((out G V i).trans (Equiv.sigmaCongrRight (args h e i)).symm)

theorem decomposition_eq : decomposition h e i = h.out ν δ i := by
  apply Equiv.ext; intro x
  change (Equiv.sigmaCongrRight _).symm (out G V i (coordinates h e (.member i) x)) = _
  rw [split, Equiv.symm_apply_apply]

variable {i} {c : G.Tag i} {a : Ty H.params}

def method (o : G.Op ν i c a) : Val δ a :=
  let m := decomposition h e i
  o.eval δ (fun xs => m.symm ⟨c, xs⟩) (fun x => decide ((m x).1 = c)) fun x =>
    let p := m x
    if hit : p.1 = c then hit ▸ p.2 else fun j => ((G.args ν i c j).denote δ).point

theorem method_eq (o : G.Op ν i c a) : method h e o = h.evalOp δ o := by
  unfold method; rw [decomposition_eq]; rfl

end

/-- Leaf coordinates can use the native table convention or another
datatype's representation. They can vary even with phantom arguments. -/
abbrev Leaves (H : Header) := Sizes H.lengths → TyEnv H.params → H.Atom → Type

abbrev LeafMaps (D : TypeModel) (V : Leaves H) :=
  ∀ ν δ a, H.values D ν δ a ≃ V ν δ a

def nativeLeaves (D : TypeModel) : LeafMaps D (fun ν δ a => Native D δ (a.val.erase ν) : Leaves H) :=
  fun ν δ a => nativeEquiv D δ (a.val.erase ν)

variable {V : Leaves H} (e : LeafMaps D V)

/-- Define the whole primitive table without accessing any term or sentence. -/
def table : Table D G.fragment
  | _, .op ν _ _ o, δ => nativeEquiv D δ _ (method h (e ν δ) o)

theorem table_eq : table h e = encodeTable h.model := by
  funext s sym δ
  cases sym with | op ν i c o => exact congrArg (nativeEquiv D δ _) (method_eq h (e ν δ) o)

theorem holds_iff (q : Sentence G.fragment) :
    (translate q).holds ⟨D, table h e⟩ ↔ q.holds ⟨D, h.model⟩ := by
  rw [satisfaction, table_eq, restrict, decodeTable_encodeTable]

end Silmaril.Logic.Lem.ToIsabelle.Variant.Regular
