module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcRow.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms
public import Silmaril.SSA.Isotope.LetCase.Thms

/-! # Proofs: source rows elaborate to open row certificates -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty

section Rename

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] {labels : Nat}

/-- Rename bound slots as a substitution. -/
abbrev ren {n m : Nat} (ρ : Fin n → Fin m) : Fin n → LTm F m := fun i => .bv (ρ i)

theorem upSub_ren {n m : Nat} (ρ : Fin n → Fin m) :
    LetCase.LocallyNameless.Tm.upSub (ren (F := F) ρ) = ren (LetCase.LocallyNameless.Tm.up ρ) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem bindName_agree {n m : Nat} {N₁ : Names V n} {N₂ : Names V m} (ρ : Fin n → Fin m) (x z : V)
    (h : z ≠ x → N₂ z = (N₁ z).map ρ) :
    bindName N₂ x z = (bindName N₁ x z).map (LetCase.LocallyNameless.Tm.up ρ) := by
  by_cases hz : z = x
  · simp [bindName, hz, LetCase.LocallyNameless.Tm.up]
  · simp only [bindName, hz, ↓reduceIte, h hz, Option.map_map]
    rfl

theorem value_rename {n m : Nat} (ρ : Fin n → Fin m) {N₁ : Names V n} {N₂ : Names V m} :
    ∀ (v : Val V), (∀ x ∈ v.fv, N₂ x = (N₁ x).map ρ) →
      value N₂ v = (value N₁ v).map (LetCase.LocallyNameless.Tm.bsubst (ren (F := F) ρ))
  | .var x, h => by
      rw [value, value, h x (by simp [Val.fv])]
      cases N₁ x <;> rfl
  | .unit, _ => rfl
  | .pair a b, h => by
      rw [value, value, value_rename ρ a (fun x hx => h x (by simp [Val.fv, hx])),
        value_rename ρ b (fun x hx => h x (by simp [Val.fv, hx]))]
      cases value N₁ a <;> cases value N₁ b <;> rfl

theorem operand_rename {n m : Nat} (ρ : Fin n → Fin m) {N₁ : Names V n} {N₂ : Names V m} (o : Op V F)
    (h : ∀ x ∈ o.fv, N₂ x = (N₁ x).map ρ) :
    operand N₂ o = (operand N₁ o).map (LetCase.LocallyNameless.Tm.bsubst (ren (F := F) ρ)) := by
  cases o with
  | val v => exact value_rename ρ v h
  | app f a =>
      simp only [operand]
      rw [value_rename ρ a h]
      cases value N₁ a <;> rfl
  | inl a | inr a =>
      simp only [operand]
      rw [value_rename ρ a h]
      cases value N₁ a <;> rfl
  | abort _ => rfl

theorem term_rename (index : K → Option (Fin labels)) :
    ∀ {n m : Nat} (ρ : Fin n → Fin m) {N₁ : Names V n} {N₂ : Names V m} (t : CFG.Term V K F),
      (∀ x ∈ t.toRegion.fv, N₂ x = (N₁ x).map ρ) →
      term index N₂ t = (term index N₁ t).map (LambdaSSA.Flat.bsubst (ren (F := F) ρ))
  | _, _, ρ, N₁, N₂, .br k arg, h => by
      simp only [term]
      rw [value_rename ρ arg (fun x hx => h x (by simpa [CFG.Term.toRegion, Region.fv] using hx))]
      cases index k <;> cases value N₁ arg <;> rfl
  | _, _, ρ, N₁, N₂, .case o x l y r, h => by
      simp only [CFG.Term.toRegion, Region.fv, Finset.mem_union, Finset.mem_erase] at h
      simp only [term]
      rw [operand_rename ρ o (fun z hz => h z (Or.inl (Or.inl hz))),
        term_rename index (LetCase.LocallyNameless.Tm.up ρ) l
          (fun z hz => bindName_agree ρ x z (fun hne => h z (Or.inl (Or.inr ⟨hne, hz⟩)))),
        term_rename index (LetCase.LocallyNameless.Tm.up ρ) r
          (fun z hz => bindName_agree ρ y z (fun hne => h z (Or.inr ⟨hne, hz⟩)))]
      cases operand N₁ o <;> cases term index (bindName N₁ x) l <;> cases term index (bindName N₁ y) r <;>
        simp [LambdaSSA.Flat.bsubst, upSub_ren]

theorem body_rename (index : K → Option (Fin labels)) :
    ∀ {n m : Nat} (ρ : Fin n → Fin m) {N₁ : Names V n} {N₂ : Names V m} (b : CFG.Body V K F),
      (∀ x ∈ b.toRegion.fv, N₂ x = (N₁ x).map ρ) →
      body index N₂ b = (body index N₁ b).map (LambdaSSA.Flat.bsubst (ren (F := F) ρ))
  | _, _, ρ, _, _, .term t, h => term_rename index ρ t h
  | _, _, ρ, N₁, N₂, .let1 x o rest, h => by
      simp only [CFG.Body.toRegion, Region.fv, Finset.mem_union, Finset.mem_erase] at h
      simp only [body]
      rw [operand_rename ρ o (fun z hz => h z (Or.inl hz)),
        body_rename index (LetCase.LocallyNameless.Tm.up ρ) rest
          (fun z hz => bindName_agree ρ x z (fun hne => h z (Or.inr ⟨hne, hz⟩)))]
      cases operand N₁ o <;> cases body index (bindName N₁ x) rest <;> simp [LambdaSSA.Flat.bsubst, upSub_ren]
  | _, _, ρ, N₁, N₂, .let2 x y o rest, h => by
      simp only [CFG.Body.toRegion, Region.fv, Finset.mem_union, Finset.mem_erase] at h
      simp only [body]
      rw [operand_rename ρ o (fun z hz => h z (Or.inl hz)),
        body_rename index (LetCase.LocallyNameless.Tm.up (LetCase.LocallyNameless.Tm.up ρ)) rest
          (fun z hz => bindName_agree _ y z (fun hne => bindName_agree ρ x z
            (fun hne' => h z (Or.inr ⟨hne', hne, hz⟩))))]
      cases operand N₁ o <;> cases body index (bindName (bindName N₁ x) y) rest <;>
        simp [LambdaSSA.Flat.bsubst, upSub_ren]

end Rename

section Accepted

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V] [DecidableEq K] {n : Nat}

/-- An accepted capture-exposing elaboration elaborates every block body. -/
theorem elaborateCaptures_block {graph : CFG V K F} {exits : List K} {captures : Fin n → V}
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n}
    (accepted : elaborateCaptures graph exits captures = some g) (j : Fin graph.blocks.length) :
    body (labelIndex graph.blocks exits) (captureNames captures graph.blocks[j].2.param) graph.blocks[j].2.body =
      some (g.block j) := by
  simp only [elaborateCaptures, elaborateWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  exact tabulate_some' _ _ hblocks j

end Accepted

section Row

universe v w

variable {V K : Type w} [DecidableEq V] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c exits blocks : Nat}

/-- The register context of the inlined continuation: its state at slot `0`
and capture `j` at slot `j + 3`, past the request result and the parameter. -/
def inlineρ (c : Nat) : Fin (c + 1) → Fin (c + 3) := Fin.cases 0 (fun j => j.succ.succ.succ)

theorem inline_agree (captures : Fin c → V) {param r p : V} (hr : r ∉ Finset.univ.image captures)
    (hp : param ∉ Finset.univ.image captures) (z : V) (hz : z ∈ insert p (Finset.univ.image captures)) :
    bindName (bindName (captureNames captures param) r) p z = (captureNames captures p z).map (inlineρ c) := by
  by_cases hzp : z = p
  · subst hzp
    simp [captureNames, bindName, inlineρ]
  · have hzC : z ∈ Finset.univ.image captures := by simpa [hzp] using hz
    have hzr : z ≠ r := fun e => hr (e ▸ hzC)
    have hzq : z ≠ param := fun e => hp (e ▸ hzC)
    simp only [captureNames, bindName, hzp, hzr, hzq, ↓reduceIte, Option.map_map]
    rfl

theorem upSub_capσ (c : Nat) :
    LetCase.LocallyNameless.Tm.upSub (fun j => (LambdaSSA.capσ (Φ := Φ) c j).lift) = ren (F := Φ) (inlineρ c) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

omit [DecidableEq V] [HasTy Φ (Ty α)] [DecidableEq α] in
theorem value_opFree' {n : Nat} (names : Names V n) :
    ∀ (v : Val V) {t : LTm Φ n}, value names v = some t → opFree t = true
  | .var _, t, h => by
    simp only [value, Option.map_eq_some_iff] at h
    obtain ⟨i, -, rfl⟩ := h
    rfl
  | .unit, t, h => by
    simp only [value, Option.some.injEq] at h
    subst h
    rfl
  | .pair a b, t, h => by
    simp only [value, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ta, ha, tb, hb, rfl⟩ := h
    simp [opFree, value_opFree' names a ha, value_opFree' names b hb]

namespace SrcRow

variable (index : K → Option (Fin (blocks + exits))) (captures : Fin c → V) (β : BoundCtx (Ty α) c)
  (R : Fin blocks → Ty α) (D : Fin exits → Ty α)

/-- Unfold one `cons` step of the typed elaboration. -/
theorem toORow_cons_eq {param r p : V} {f : Φ} {a v : Val V} {M A : Ty α} {rest : SrcRow V K Φ α}
    {o : ORowChain Φ β R D A} (h : toORow index captures β R D param A (cons r f a p M v rest) = some o) :
    ∃ a' v' w o', value (captureNames captures param) a = some a' ∧
      value (bindName (captureNames captures param) r) v = some v' ∧
      Body.check? (append ![M] D) (β.snoc A)
        (.let₁ (.op f a') (.br (0 : Fin (1 + exits)) v') : LambdaSSA.Flat Φ (1 + exits) (c + 1)) = some w ∧
      toORow index captures β R D p M rest = some o' ∧ o = .cons M w o' := by
  simp only [toORow] at h
  split at h
  · rename_i a' v' ha hv
    split at h
    · rename_i w o' hw ho
      cases h
      exact ⟨a', v', w, o', ha, hv, hw, ho, rfl⟩
    · cases h
  · cases h

/-- **A certified source row elaborates to its open row certificate.** -/
theorem toORow_code : ∀ (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A},
    src.wf (Finset.univ.image captures) param = true → toORow index captures β R D param A src = some o →
    NamedFlat.body index (captureNames captures param) src.body = some o.code
  | .last b, param, A, o, _, h => by
      simp only [toORow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, w, -, rfl⟩ := h
      exact hf
  | .cons r f a p M v rest, param, A, o, hwf, h => by
      obtain ⟨a', v', w, o', ha, hv, -, ho, rfl⟩ := toORow_cons_eq index captures β R D h
      simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨⟨⟨⟨hr, -⟩, hq⟩, hfv⟩, hrest⟩ := hwf
      have ih := toORow_code rest p M hrest ho
      have hren := body_rename index (inlineρ c) (N₁ := captureNames captures p)
        (N₂ := bindName (bindName (captureNames captures param) r) p) rest.body
        (fun z hz => inline_agree captures hr hq z (hfv hz))
      rw [ih] at hren
      simp only [SrcRow.body, NamedFlat.body, operand, ha, hv, hren, Option.map_some, Option.bind_some,
        ORowChain.code, LambdaSSA.Flat.inlineC]
      simp [upSub_capσ]

/-- **The pending count is the source depth.** -/
theorem toORow_depth : ∀ (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A},
    toORow index captures β R D param A src = some o → o.mids.length = src.depth
  | .last b, param, A, o, h => by
      simp only [toORow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨f, -, w, -, rfl⟩ := h
      rfl
  | .cons r f a p M v rest, param, A, o, h => by
      obtain ⟨a', v', w, o', -, -, -, ho, rfl⟩ := toORow_cons_eq index captures β R D h
      simp [ORowChain.mids, depth, toORow_depth rest p M ho]

/-- **Every elaborated segment is one-request.** -/
theorem toORow_oneRequest : ∀ (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A},
    src.wf (Finset.univ.image captures) param = true → toORow index captures β R D param A src = some o →
    o.OneRequest
  | .last b, param, A, o, hwf, h => by
      simp only [toORow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, w, -, rfl⟩ := h
      exact ⟨fun s hs => by simp [ORowChain.mids] at hs, body_oneRequest' index _ b hwf hf⟩
  | .cons r f a p M v rest, param, A, o, hwf, h => by
      obtain ⟨a', v', w, o', ha, hv, -, ho, rfl⟩ := toORow_cons_eq index captures β R D h
      simp only [wf, Bool.and_eq_true] at hwf
      have ih := toORow_oneRequest rest p M hwf.2 ho
      refine ⟨fun s hs => ?_, ih.2⟩
      simp only [ORowChain.mids, List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp [oneRequestBlock, value_opFree' _ a ha, Flat.opFree, value_opFree' _ v hv]
      · exact ih.1 s hs

/-- **Explicit enumeration states give enumeration intermediates.** -/
theorem toORow_enum : ∀ (src : SrcRow V K Φ α) (param : V) (A : Ty α) {o : ORowChain Φ β R D A},
    src.EnumStates → toORow index captures β R D param A src = some o → o.Enum
  | .last b, param, A, o, _, h => by
      simp only [toORow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨f, -, w, -, rfl⟩ := h
      trivial
  | .cons r f a p M v rest, param, A, o, he, h => by
      obtain ⟨a', v', w, o', -, -, -, ho, rfl⟩ := toORow_cons_eq index captures β R D h
      exact ⟨he.1, toORow_enum rest p M he.2 ho⟩

end SrcRow

end Row

end Silmaril.Isotope.Bridge.NamedFlat
