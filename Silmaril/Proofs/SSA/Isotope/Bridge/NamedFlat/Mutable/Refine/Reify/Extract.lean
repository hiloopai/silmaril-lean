module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Thms
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Set.Finite.Lattice

/-! # Proofs: a finite paired machine from the observation order -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Silmaril.Isotope.Bridge.NamedFlat

open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom obs)
open LambdaSSA.Semantics.Interaction (Event)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Isotope.Semantics (encodeValue)

variable {α F : Type} [HasTy F (Ty α)] {le : F → F → Bool}

omit [HasTy F (Ty α)] in
theorem encodeValue_castX {X Y : Ty α} (e : X = Y) (v : CVal α F X) :
    encodeValue _ Y (e ▸ v : CVal α F Y) = encodeValue _ X v := by
  subst e
  rfl

omit [HasTy F (Ty α)] in
theorem finite_cval : ∀ {T : Ty α}, IsSum T → Finite (CVal α F T)
  | _, .unit => inferInstanceAs (Finite PUnit)
  | _, .coprod (A := A) (B := B) hA hB => by
    have : Finite (CVal α F A) := finite_cval hA
    have : Finite (CVal α F B) := finite_cval hB
    exact (inferInstance : Finite (CVal α F A ⊕ CVal α F B))

omit [HasTy F (Ty α)] in
/-- A packed exit value decomposes into its exit index and payload. -/
theorem packed_decompose_list :
    ∀ (L : List (Ty α)) (x : CVal α F (packedExitType L)),
      ∃ (k : Fin L.length) (w : CVal α F (L.get k)),
        encodeValue _ (packedExitType L) x = packedExitValue k.val (encodeValue _ (L.get k) w)
  | [], x => x.elim
  | A :: L, x => by
    rcases (x : CVal α F A ⊕ CVal α F (packedExitType L)) with a | b
    · exact ⟨⟨0, by simp⟩, a, rfl⟩
    · obtain ⟨k, w, e⟩ := packed_decompose_list L b
      refine ⟨k.succ, w, ?_⟩
      change Silmaril.Isotope.Value.inr (encodeValue _ (packedExitType L) b) = _
      rw [e]
      rfl

omit [HasTy F (Ty α)] in
theorem packed_decompose {n : Nat} (D : Fin n → Ty α) (x : CVal α F (packedExitType (List.ofFn D))) :
    ∃ (k : Fin n) (w : CVal α F (D k)),
      encodeValue _ (packedExitType (List.ofFn D)) x = packedExitValue k.val (encodeValue _ (D k) w) := by
  obtain ⟨k, w, e⟩ := packed_decompose_list (List.ofFn D) x
  have hk : (List.ofFn D).get k = D (Fin.cast (List.length_ofFn) k) := by simp; rfl
  exact ⟨Fin.cast List.length_ofFn k, hk ▸ w, by rw [e, encodeValue_castX]; rfl⟩

/-- Reachability extends by one exchange. -/
theorem reach_snoc {t u : RTree α F} (hr : Reach t u) {f : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (hu : u = vis (Event.call f (encodeValue _ _ a)) k)
    (y : CVal α F (instrTrg (τ := Ty α) f)) : Reach t (k (encodeValue _ _ y)) := by
  induction hr with
  | refl t => exact .step f a k y hu (.refl _)
  | step f' a' k' y' ht _ ih => exact .step f' a' k' y' ht (ih hu)

/-- The right side extends by a related exchange, with the casts. -/
theorem reach_snoc_right (hsig : LabelSig (α := α) le) {t u : RTree α F} (hr : Reach t u) {f g : F}
    (hl : le f g = true) {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (hu : u = vis (Event.call g (encodeValue _ _ a)) k)
    (y : CVal α F (instrTrg (τ := Ty α) f)) : Reach t (k (encodeValue _ _ y)) := by
  have hs := hsig f g hl
  have := reach_snoc hr (f := g) (a := hs.1 ▸ a) (k := k) (by rw [hu, encodeValue_castX]) (hs.2 ▸ y)
  rwa [encodeValue_castX] at this

section Machine

variable {n : Nat} {D : Fin n → Ty α} {P : Ty α}

/-- The reachable observation-ordered pairs, from the roots `(t v, t' v)`. -/
def pairSet (le : F → F → Bool) (D : Fin n → Ty α) (t t' : CVal α F P → RTree α F) : Set (RTree α F × RTree α F) :=
  {q | ObsLe le (obs (packedExitType (List.ofFn D)) q.1) (obs (packedExitType (List.ofFn D)) q.2) ∧
    ∃ v, Reach (t v) q.1 ∧ Reach (t' v) q.2}

/-- The specification of a node at the pair `q`, with successors read back
by `back`. -/
def NodeSpec {m : Nat} (back : Fin m → RTree α F × RTree α F) (q : RTree α F × RTree α F) :
    PNode le m D → Prop
  | .exit k w => q.1 = pure (packedExitValue k.val (encodeValue _ (D k) w)) ∧
      q.2 = pure (packedExitValue k.val (encodeValue _ (D k) w))
  | .req φ a s => ∃ kk kk' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F,
      q.1 = vis (Event.call φ.lo (encodeValue _ _ a)) kk ∧ q.2 = vis (Event.call φ.hi (encodeValue _ _ a)) kk' ∧
      ∀ y, back (s y) = (kk (encodeValue _ _ y), kk' (encodeValue _ _ y))

/-- **Extraction**: an observation-ordered family of finite, total trees is
realized by a finite paired machine, on both sides, exactly. -/
theorem exists_machine (hsig : LabelSig (α := α) le) (hP : IsSum P) (t t' : CVal α F P → RTree α F)
    (hle : ∀ v, ObsLe le (obs (packedExitType (List.ofFn D)) (t v)) (obs (packedExitType (List.ofFn D)) (t' v)))
    (hfin : ∀ v, {u | Reach (t v) u}.Finite) (hfin' : ∀ v, {u | Reach (t' v) u}.Finite)
    (htot : ∀ v u, Reach (t v) u →
      (∃ x : CVal α F (packedExitType (List.ofFn D)), u = pure (encodeValue _ _ x)) ∨
      ∃ (f : F) (a : CVal α F (instrSrc (τ := Ty α) f)) (k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
        u = vis (Event.call f (encodeValue _ _ a)) k) :
    ∃ (M : PMachine le D P) (τ τ' : Fin M.m → RTree α F), Realizes M LePair.lo τ ∧ Realizes M LePair.hi τ' ∧
      ∀ v, τ (M.init v) = t v ∧ τ' (M.init v) = t' v := by
  classical
  have : Finite (CVal α F P) := finite_cval hP
  have hS : (pairSet le D t t').Finite :=
    (Set.Finite.prod (Set.finite_iUnion hfin) (Set.finite_iUnion hfin')).subset fun q hq => by
      obtain ⟨_, v, h1, h2⟩ := hq
      exact ⟨Set.mem_iUnion.mpr ⟨v, h1⟩, Set.mem_iUnion.mpr ⟨v, h2⟩⟩
  have := hS.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (pairSet le D t t')
  have hclose : ∀ q ∈ pairSet le D t t', ∀ (f g : F) (hl : le f g = true) (a : CVal α F (instrSrc (τ := Ty α) f))
      (kk kk' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      q.1 = vis (Event.call f (encodeValue _ _ a)) kk → q.2 = vis (Event.call g (encodeValue _ _ a)) kk' →
      ∀ y : CVal α F (instrTrg (τ := Ty α) f), (kk (encodeValue _ _ y), kk' (encodeValue _ _ y)) ∈ pairSet le D t t' := by
    rintro q ⟨hobs, v, hr, hr'⟩ f g hl a kk kk' h1 h2 y
    rw [h1, h2] at hobs
    exact ⟨obsLe_succ' hsig hl hobs y, v, reach_snoc hr h1 y, reach_snoc_right hsig hr' hl h2 y⟩
  have hnode : ∀ j : Fin m, ∃ nd : PNode le m D, NodeSpec (fun j => (e.symm j).1) (e.symm j).1 nd := by
    intro j
    have hq := (e.symm j).2
    obtain ⟨hobs, v, hr, hr'⟩ := hq
    rcases htot v _ hr with ⟨x, hx⟩ | ⟨f, a, kk, hx⟩
    · obtain ⟨k, w, hw⟩ := packed_decompose D x
      refine ⟨.exit k w, ?_, ?_⟩
      · rw [hx, hw]
      · rw [obsLe_exit' hx hobs, hw]
    · obtain ⟨g, kk', hl, hx'⟩ := obsLe_request' hx hobs
      exact ⟨.req ⟨(f, g), hl⟩ a
          (fun y => e ⟨(kk (encodeValue _ _ y), kk' (encodeValue _ _ y)), hclose _ (e.symm j).2 f g hl a kk kk' hx hx' y⟩),
        kk, kk', hx, hx', fun y => by simp⟩
  choose node hnode using hnode
  have hroot : ∀ v, (t v, t' v) ∈ pairSet le D t t' := fun v => ⟨hle v, v, .refl _, .refl _⟩
  refine ⟨⟨m, node, fun v => e ⟨(t v, t' v), hroot v⟩⟩, fun j => (e.symm j).1.1, fun j => (e.symm j).1.2,
    fun j => ?_, fun j => ?_, fun v => by simp⟩
  · have h := hnode j
    change (node j).Realizes LePair.lo _ _
    generalize node j = nd at h
    cases nd with
    | exit k w => exact h.1
    | req φ a s =>
      obtain ⟨kk, kk', h1, -, h3⟩ := h
      exact ⟨kk, h1, fun y => by simp only at h3 ⊢; rw [h3 y]⟩
  · have h := hnode j
    change (node j).Realizes LePair.hi _ _
    generalize node j = nd at h
    cases nd with
    | exit k w => exact h.2
    | req φ a s =>
      obtain ⟨kk, kk', -, h2, h3⟩ := h
      exact ⟨kk', h2, fun y => by simp only at h3 ⊢; rw [h3 y]⟩

end Machine

end Silmaril.Isotope.Bridge.NamedFlat
