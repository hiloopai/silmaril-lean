module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeWf
import Silmaril.Wasm.Wax.Full.Compile.Validate.Names.Thms

public section

/-! # Coherence of `canonTable`

Equivalent types have equal canonical classes. Their groups therefore have the same key and
they sit at the same position, so their subtypes agree after their references are mapped
to canonical classes. That gives the same kind and equivalent supertypes. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- The subtypes of a list of groups, in index order. -/
def flat (P : List BRecType) : List BSubType := P.flatMap fun g => g.toList.map (·.2)

/-- How a group at `b` of size `n` refers to type `y` in its key. -/
def refAt (T : Array (Nat × Nat)) (b n y : Nat) : CIdx :=
  if y < b then .canon T[y]!.1 T[y]!.2 else if y < b + n then .inner (y - b) else .bad y

/-- The invariant of the fold: every processed group has its key at its class id, and its
members carry that id and their positions. -/
structure Inv (P : List BRecType) (st : CanonSt) : Prop where
  size : st.tbl.size = (flat P).length
  grp : ∀ L g R, P = L ++ g :: R → ∃ gid,
    st.keys[gid]? =
      some (g.toList.map fun p => mapSub (refAt st.tbl (flat L).length g.size) p.2) ∧
    ∀ q < g.size, st.tbl[(flat L).length + q]? = some (gid, q)

theorem flat_append (P Q : List BRecType) : flat (P ++ Q) = flat P ++ flat Q := by
  simp [flat]

theorem flat_cons (g : BRecType) (P : List BRecType) :
    flat (g :: P) = g.toList.map (·.2) ++ flat P := by simp [flat]

theorem refAt_append {T : Array (Nat × Nat)} {X : Array (Nat × Nat)} {b n : Nat}
    (hb : b ≤ T.size) : refAt (T ++ X) b n = refAt T b n := by
  funext y
  unfold refAt
  by_cases hy : y < b
  · have hyT : y < T.size := by omega
    have : (T ++ X)[y]! = T[y]! := by
      rw [getElem!_pos (T ++ X) y (by simp; omega), getElem!_pos T y hyT,
        Array.getElem_append_left hyT]
    simp [hy, this]
  · simp [hy]

theorem split_snoc {P L R : List BRecType} {g g' : BRecType}
    (h : P ++ [g] = L ++ g' :: R) :
    (R = [] ∧ L = P ∧ g' = g) ∨ ∃ R', R = R' ++ [g] ∧ P = L ++ g' :: R' := by
  rcases List.eq_nil_or_concat R with rfl | ⟨R', h', hR⟩
  · left
    have h2 : P ++ [g] = L ++ [g'] := h
    obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
    simp only [List.cons.injEq, and_true] at h4
    exact ⟨rfl, h3.symm, h4.symm⟩
  · right
    rw [hR] at h
    have h2 : P ++ [g] = (L ++ g' :: R') ++ [h'] := by simpa [List.append_assoc] using h
    obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
    simp only [List.cons.injEq, and_true] at h4
    exact ⟨R', by rw [hR, h4, List.concat_eq_append], h3⟩

theorem canonStep_f (st : CanonSt) (n : Nat) :
    (fun x => if h : x < st.tbl.size then CIdx.canon st.tbl[x].1 st.tbl[x].2
      else if x < st.tbl.size + n then .inner (x - st.tbl.size) else .bad x) =
    refAt st.tbl st.tbl.size n := by
  funext y
  unfold refAt
  by_cases hy : y < st.tbl.size
  · simp [hy]
  · simp [hy]

theorem inv_step {P : List BRecType} {st : CanonSt} (I : Inv P st) (g : BRecType) :
    Inv (P ++ [g]) (canonStep st g) := by
  refine ⟨?_, ?_⟩
  · simp [canonStep_size, I.size, flat]
  · intro L g' R hsplit
    have htbl : (canonStep st g).tbl = st.tbl ++ ((List.range g.size).map (fun p =>
        ((st.keys.findIdx? (· == g.toList.map fun p =>
          mapSub (refAt st.tbl st.tbl.size g.size) p.2)).getD st.keys.size, p))).toArray := by
      simp [canonStep, canonStep_f]
    have hkeys : ∀ (i : Nat) (k : List (SubType CIdx Empty)), st.keys[i]? = some k →
        (canonStep st g).keys[i]? = some k := by
      intro i k hk
      simp only [canonStep]
      split
      · have hi := (Array.getElem?_eq_some_iff.mp hk).1
        rw [Array.getElem?_push]; simp [Nat.ne_of_lt hi, hk]
      · exact hk
    rcases split_snoc hsplit with ⟨rfl, rfl, rfl⟩ | ⟨R', rfl, rfl⟩
    · -- the new group
      have hb : (flat L).length = st.tbl.size := I.size.symm
      rw [hb, htbl, refAt_append (Nat.le_refl _)]
      generalize hkey : (g'.toList.map fun p => mapSub (refAt st.tbl st.tbl.size g'.size) p.2) = key
      have hsk : (canonStep st g').keys =
          if (st.keys.findIdx? (· == key)).getD st.keys.size = st.keys.size then
            st.keys.push key else st.keys := by
        simp [canonStep, canonStep_f, hkey]
      refine ⟨(st.keys.findIdx? (· == key)).getD st.keys.size, ?_, fun q hq => ?_⟩
      · rw [hsk]
        cases hf : st.keys.findIdx? (· == key) with
        | none => simp
        | some i =>
          obtain ⟨hi, hki, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
          simp only [Option.getD_some, Nat.ne_of_lt hi, ite_false]
          simp only [beq_iff_eq] at hki
          rw [Array.getElem?_eq_getElem hi, hki]
      · rw [Array.getElem?_append_right (by omega)]
        simp [hq]
    · -- an earlier group
      obtain ⟨gid, hk, hm⟩ := I.grp L g' R' rfl
      have hb : (flat L).length + g'.size ≤ st.tbl.size := by
        rw [I.size, flat_append, flat_cons]; simp
      refine ⟨gid, ?_, fun q hq => ?_⟩
      · rw [htbl, refAt_append (by omega)]; exact hkeys gid _ hk
      · rw [htbl, Array.getElem?_append_left (by omega)]; exact hm q hq

theorem inv_foldl : ∀ (G P : List BRecType) (st : CanonSt), Inv P st →
    Inv (P ++ G) (G.foldl canonStep st)
  | [], P, st, I => by simpa using I
  | g :: G, P, st, I => by
    have := inv_foldl G (P ++ [g]) (canonStep st g) (inv_step I g)
    simpa [List.foldl, List.append_assoc] using this

theorem inv_canonTable (G : List BRecType) : Inv G (G.foldl canonStep {}) := by
  simpa using inv_foldl G [] {} ⟨rfl, fun L g R h => by simp at h⟩

/-- Where type `x` sits: its group, the group's base, and its subtype. -/
theorem locate : ∀ (P : List BRecType) (x : Nat), x < (flat P).length →
    ∃ L g R, P = L ++ g :: R ∧ (flat L).length ≤ x ∧ x < (flat L).length + g.size ∧
      (flat P)[x]? = (g.toList.map (·.2))[x - (flat L).length]?
  | [], x, hx => by simp [flat] at hx
  | g :: P, x, hx => by
    by_cases hlt : x < g.size
    · exact ⟨[], g, P, rfl, by simp [flat], by simpa [flat] using hlt, by
        rw [flat_cons, List.getElem?_append_left (by simpa using hlt)]; simp [flat]⟩
    · have hx' : x - g.size < (flat P).length := by
        rw [flat_cons] at hx; simp at hx; omega
      obtain ⟨L, g', R, rfl, h₁, h₂, h₃⟩ := locate P (x - g.size) hx'
      refine ⟨g :: L, g', R, rfl, ?_, ?_, ?_⟩
      · rw [flat_cons]; simp; omega
      · rw [flat_cons]; simp; omega
      · rw [flat_cons, List.getElem?_append_right (by simp; omega), flat_cons]
        simp only [List.length_map, Array.length_toList, List.length_append] at h₃ ⊢
        rw [show x - g.size = x - Array.size g from rfl] at h₃
        rw [h₃]; congr 1; omega

/-- The composite kind, for any index type. -/
def cKind {ι α : Type} : CompType ι α → Nat
  | .func _ => 0 | .struct _ => 1 | .array _ => 2 | .cont _ => 3

theorem cKind_compKind (c : BCompType) : cKind c = compKind c := by cases c <;> rfl

theorem mapSub_kind {f : Nat → CIdx} (s : BSubType) : cKind (mapSub f s).typ = cKind s.typ := by
  rcases s with ⟨typ, _, _, _, _⟩
  cases typ <;> rfl

/-- The class of every member of a placed group. -/
theorem member_class {G : List BRecType} (I : Inv G (G.foldl canonStep {})) {x : Nat}
    (hx : x < (flat G).length) : ∃ L g R gid, G = L ++ g :: R ∧
      (flat L).length ≤ x ∧ x < (flat L).length + g.size ∧
      (G.foldl canonStep {}).keys[gid]? = some (g.toList.map fun p =>
        mapSub (refAt (G.foldl canonStep {}).tbl (flat L).length g.size) p.2) ∧
      (∀ q < g.size, (G.foldl canonStep {}).tbl[(flat L).length + q]? = some (gid, q)) ∧
      (flat G)[x]? = (g.toList.map (·.2))[x - (flat L).length]? := by
  obtain ⟨L, g, R, hG, h₁, h₂, h₃⟩ := locate G x hx
  obtain ⟨gid, hk, hm⟩ := I.grp L g R hG
  exact ⟨L, g, R, gid, hG, h₁, h₂, hk, hm, h₃⟩

/-- Two references that map to the same key entry name the same class. -/
theorem refAt_class {T : Array (Nat × Nat)} {b₁ b₂ n gid a c : Nat}
    (hm₁ : ∀ q < n, T[b₁ + q]? = some (gid, q))
    (hm₂ : ∀ q < n, T[b₂ + q]? = some (gid, q))
    (ha : a < b₁ + n) (hc : c < b₂ + n) (haT : a < T.size) (hcT : c < T.size)
    (h : refAt T b₁ n a = refAt T b₂ n c) : T[a]! = T[c]! := by
  unfold refAt at h
  by_cases h₁ : a < b₁ <;> by_cases h₂ : c < b₂ <;>
    simp only [h₁, h₂, ha, hc, ↓reduceIte, reduceCtorEq] at h
  · simp only [CIdx.canon.injEq] at h; exact Prod.ext h.1 h.2
  · simp only [CIdx.inner.injEq] at h
    have e₁ := hm₁ (a - b₁) (by omega)
    have e₂ := hm₂ (c - b₂) (by omega)
    rw [show b₁ + (a - b₁) = a by omega] at e₁
    rw [show b₂ + (c - b₂) = c by omega, ← h] at e₂
    rw [getElem!_pos T a haT, getElem!_pos T c hcT]
    exact Option.some.inj ((Array.getElem?_eq_getElem haT).symm.trans
      (e₁.trans (e₂.symm.trans (Array.getElem?_eq_getElem hcT))))

/-- **Coherence of the canonical classes** of accepted type definitions. -/
theorem canon_coherent {gs : List BRecType} (h : checkTypeDefs (gs.map eraseRec) = .ok ()) :
    ∀ x y, (TypeEnv.ofGroups gs).eqv x y = true →
      (TypeEnv.ofGroups gs).kindOf x = (TypeEnv.ofGroups gs).kindOf y ∧
      (TypeEnv.ofGroups gs).supEqv ((TypeEnv.ofGroups gs).sup? x)
        ((TypeEnv.ofGroups gs).sup? y) = true := by
  intro x y hxy
  generalize hG : gs.map eraseRec = G at h
  have hE : TypeEnv.ofGroups gs = TypeEnv.ofGroups G := by rw [← hG, ofGroups_eraseRec]
  have hGG : G.map eraseRec = G := by rw [← hG, map_eraseRec_idem]
  have htypes : ∀ z : Nat, (TypeEnv.ofGroups G).types[z]? = (flat G)[z]? := by
    intro (z : Nat); simp only [TypeEnv.ofGroups, hGG, List.getElem?_toArray, flat]
  have hcanon : (TypeEnv.ofGroups G).canon = (G.foldl canonStep {}).tbl := by
    simp only [TypeEnv.ofGroups, hGG, canonTable]
  rw [hE] at hxy ⊢
  have I := inv_canonTable G
  generalize hst : G.foldl canonStep {} = st at I hcanon
  have hsuper := checkGroups_super (E := TypeEnv.ofGroups G) (base := 0) h
  -- the equivalence, unfolded
  simp only [TypeEnv.eqv, hcanon, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxy
  obtain ⟨⟨hx, hy⟩, hT⟩ := hxy
  rw [I.size] at hx hy
  rw [← hst] at I
  obtain ⟨L₁, g₁, R₁, gid₁, -, hb₁, hn₁, hk₁, hm₁, hf₁⟩ := member_class I hx
  obtain ⟨L₂, g₂, R₂, gid₂, -, hb₂, hn₂, hk₂, hm₂, hf₂⟩ := member_class I hy
  rw [hst] at hk₁ hm₁ hk₂ hm₂ I
  -- both classes, and their equality
  have hcx : st.tbl[x]? = some (gid₁, x - (flat L₁).length) := by
    have := hm₁ (x - (flat L₁).length) (by omega); rwa [show (flat L₁).length +
      (x - (flat L₁).length) = x by omega] at this
  have hcy : st.tbl[y]? = some (gid₂, y - (flat L₂).length) := by
    have := hm₂ (y - (flat L₂).length) (by omega); rwa [show (flat L₂).length +
      (y - (flat L₂).length) = y by omega] at this
  rw [getElem!_pos st.tbl x (by rw [I.size]; exact hx),
    getElem!_pos st.tbl y (by rw [I.size]; exact hy)] at hT
  have ex := (Array.getElem?_eq_some_iff.mp hcx).2
  have ey := (Array.getElem?_eq_some_iff.mp hcy).2
  rw [ex, ey, Prod.mk.injEq] at hT
  obtain ⟨rfl, hp⟩ := hT
  -- the same key, so the same mapped subtype at the same position
  rw [hk₁, Option.some.injEq] at hk₂
  have hlen : g₁.size = g₂.size := by
    have := congrArg List.length hk₂; simpa using this
  obtain ⟨sx, hsx⟩ : ∃ s, (flat G)[x]? = some s := ⟨_, List.getElem?_eq_getElem hx⟩
  obtain ⟨sy, hsy⟩ : ∃ s, (flat G)[y]? = some s := ⟨_, List.getElem?_eq_getElem hy⟩
  have key : ∀ (g : BRecType) (r : Nat → CIdx) (q : Nat) (s : BSubType),
      (g.toList.map (·.2))[q]? = some s →
      (g.toList.map fun p => mapSub r p.2)[q]? = some (mapSub r s) := by
    intro g r q s hq
    rw [show (g.toList.map fun p => mapSub r p.2) = (g.toList.map (·.2)).map (mapSub r) by
      simp, List.getElem?_map, hq]; rfl
  have e₁ := key g₁ (refAt st.tbl (flat L₁).length g₁.size) _ sx (hf₁ ▸ hsx)
  have e₂ := key g₂ (refAt st.tbl (flat L₂).length g₂.size) _ sy (hf₂ ▸ hsy)
  rw [hk₂, hp, e₂, Option.some.injEq] at e₁
  have htx : (TypeEnv.ofGroups G).types[x]? = some sx := (htypes x).trans hsx
  have hty : (TypeEnv.ofGroups G).types[y]? = some sy := (htypes y).trans hsy
  refine ⟨?_, ?_⟩
  · simp only [TypeEnv.kindOf, htx, hty, Option.map_some, Option.some.injEq]
    rw [← cKind_compKind, ← cKind_compKind,
      ← mapSub_kind (f := refAt st.tbl (flat L₁).length g₁.size),
      ← mapSub_kind (f := refAt st.tbl (flat L₂).length g₂.size), e₁]
  · have hsup := congrArg SubType.supertype e₁
    simp only [mapSub] at hsup
    simp only [TypeEnv.sup?, htx, hty]
    change (TypeEnv.ofGroups G).supEqv sx.supertype sy.supertype = true
    have fx := hsuper x sx (by simpa [flat] using hsx)
    have fy := hsuper y sy (by simpa [flat] using hsy)
    simp only [Nat.zero_add, SuperFacts] at fx fy
    cases ha : sx.supertype <;> cases hc : sy.supertype <;>
      simp only [ha, hc, Option.map_none, Option.map_some, reduceCtorEq] at hsup
    · simp [TypeEnv.supEqv]
    · rename_i a c
      simp only [Option.some.injEq] at hsup
      have ⟨hax, _⟩ := fx a ha
      have ⟨hcy, _⟩ := fy c hc
      simp only [TypeEnv.supEqv, TypeEnv.eqv, hcanon, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      refine ⟨⟨by rw [I.size]; omega, by rw [I.size]; omega⟩, ?_⟩
      rw [hlen] at hsup hm₁
      exact refAt_class hm₁ hm₂ (by omega) (by omega) (by rw [I.size]; omega)
        (by rw [I.size]; omega) hsup.symm

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
