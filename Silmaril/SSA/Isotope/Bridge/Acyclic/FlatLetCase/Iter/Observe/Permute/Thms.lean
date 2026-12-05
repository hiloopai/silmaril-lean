module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Split

/-! # Permuting rows, and splitting an inlined row at any position

**Row permutation** (`permute_equiv'`). For a closed typed flat graph `g`
whose entry jumps to a row, and any finite permutation `π` of its rows, the
compiled graph is natively (LetIter `Equiv`) the compiled permuted graph
`g.permute π`, with rows `R ∘ π`.

The proof is uniformity along the typed bijection of state injections
(`permTm`): injection `i` of the packed state goes to injection `π⁻¹ i`.
- Every block's result, post-composed with it, is the relabeled block
  (`relabel_equiv`). This transports every block jump, and exits are
  untouched, so ordered exits stay fixed.
- Both compiled bodies become the same case tree of relabeled blocks.
- The entry injection is transported to `π⁻¹ i` (`let_inj_caseTree`).

No observation is used. `permute_valid` gives compiled region validity of
`g` against `g.permute π`.

**What survives relabeling.**
- One-request blocks (`oneRequestBlock_relabel'`).
- Inlined rows: `RowChain.relabel` keeps the intermediate segments and
  relabels the last one, and its code is the relabeled inlined block
  (`RowChain.code_relabel'`).
- One-request segments and enumeration intermediates
  (`RowChain.oneRequest_relabel'`).

**Splitting at any position** (`rowGraph_equiv_split_at'`). An inlined row
`j` is natively the phase-split loop of #8050 after the transposition
`(0 j)`. `rowGraph_regionValidity_iff_obs_at` is the converse for two
graphs, each with one inlined row at any position and one-request other
rows.

**Not covered.** Several inlined rows in one graph: the split normal form of
#8050 is a LetIter loop, not a flat graph, so a second split would need that
loop as a graph with fresh phase rows, related to it by a packed-state
reassociation. Silence, mixed signatures, captures, non-enumeration states and
native RTL validity or refinement are also excluded.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Relabel

variable {Φ : Type} {blocks exits : Nat}

theorem oneRequestBlock_relabel' (ρ : Fin blocks → Fin blocks) {m : Nat} (f : Flat Φ (blocks + exits) m) :
    oneRequestBlock (f.relabel ρ) = oneRequestBlock f :=
  oneRequestBlock_relabel ρ f

variable {α : Type} [HasTy Φ (Ty α)] {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

theorem RowChain.code_relabel' (π : Equiv.Perm (Fin blocks)) {A : Ty α} (c : RowChain Φ R D A) :
    (c.relabel π).code = c.code.relabel π.symm :=
  RowChain.code_relabel π c

theorem RowChain.oneRequest_relabel' (π : Equiv.Perm (Fin blocks)) {A : Ty α} (c : RowChain Φ R D A)
    (h : c.OneRequest) : (c.relabel π).OneRequest ∧ ((c.Enum → (c.relabel π).Enum)) :=
  ⟨RowChain.oneRequest_relabel π c h, RowChain.enum_relabel π c⟩

end Relabel

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

section Valid

variable {Γ : LambdaSSA.VCtx (Ty α)} {r r' r'' : LambdaSSA.Region Φ} {L : LambdaSSA.LCtx (Ty α)}
  {hg : Region.HasType Γ r L} {hg' : Region.HasType Γ r' L} {hg'' : Region.HasType Γ r'' L}

/-- Compiled region validity is symmetric. -/
theorem repairedRegionValidity_symm (h : RepairedRegionValidity pe hg hg') : RepairedRegionValidity pe hg' hg := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ hc hs hp
  exact (h J M hc hs hp).symm

/-- Compiled region validity is transitive. -/
theorem repairedRegionValidity_trans (h₁ : RepairedRegionValidity pe hg hg') (h₂ : RepairedRegionValidity pe hg' hg'') :
    RepairedRegionValidity pe hg hg'' := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ hc hs hp
  exact (h₁ J M hc hs hp).trans (h₂ J M hc hs hp)

end Valid

section Permute

variable {n : Nat} {R : Fin n → Ty α} {g : FiniteCFG Φ n exits 0}

/-- **Permuting rows is a derivable equivalence.** -/
theorem permute_equiv' (π : Equiv.Perm (Fin n)) (w : Witness g BoundCtx.nil R D)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (da : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    LetIter.LocallyNameless.Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.permute π) (fun j => R (π j))) PB :=
  permute_equiv π w hentry hi da

/-- **Compiled validity of a graph against its permutation.** -/
theorem permute_valid (π : Equiv.Perm (Fin n)) (w : Witness g BoundCtx.nil R D)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (da : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a (R ⟨i.val, hi⟩))
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (g.permute π).erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' :=
  (w.regionValidity_iff_iterAbortEquiv pe (w.permute π) hg hg').mpr (.equiv (permute_equiv π w hentry hi da))

end Permute

variable {n : Nat} {R : Fin (n + 1) → Ty α}

/-- **An inlined row at any position is its phase-split normal form, natively.** -/
theorem rowGraph_equiv_split_at' {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D)
    (j : Fin (n + 1)) (c : RowChain Φ R D (R j)) (hrow : g.block j = c.code)
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n + 1)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    LetIter.LocallyNameless.Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.iter (Morphism.CaseIter.embed (rowEntry (c.front j).mids.length
          (injL ((Equiv.swap 0 j).symm ⟨i.val, hi⟩).val a)))
        (LetIter.LocallyNameless.Regroup.Chain.splitWith
          (Morphism.CaseIter.embed (postL (tailL (g.permute (Equiv.swap 0 j)) fun k => R (Equiv.swap 0 j k))))
          ((c.front j).pchain.toChain (postL (flatL (c.front j).lastSeg))) (.bv 0))) PB := by
  have := rowGraph_equiv_split_at (pe := pe) w j c hrow hentry hi da
  rwa [PChain.embed_splitTm] at this

variable [DecidableEq α] {n' : Nat} {R' : Fin (n' + 1) → Ty α}

/-- **Observational converse with one inlined row at any position.** -/
theorem rowGraph_regionValidity_iff_obs_at (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB))
    {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D) (j : Fin (n + 1)) (c : RowChain Φ R D (R j))
    (hrow : g.block j = c.code) (hone : c.OneRequest) (hE : c.Enum)
    (hblk : ∀ k, k ≠ j → oneRequestBlock (g.block k) = true) (hR : ∀ k, IsEnum (R k))
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n + 1)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {g' : FiniteCFG Φ (n' + 1) exits 0} (w' : Witness g' BoundCtx.nil R' D) (j' : Fin (n' + 1))
    (c' : RowChain Φ R' D (R' j')) (hrow' : g'.block j' = c'.code) (hone' : c'.OneRequest) (hE' : c'.Enum)
    (hblk' : ∀ k, k ≠ j' → oneRequestBlock (g'.block k) = true) (hR' : ∀ k, IsEnum (R' k))
    {i' : Fin ((n' + 1) + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n' + 1)
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  rowGraph_regionValidity_iff_obs_at_proof hvis hD w j c hrow hone hE hblk hR hentry hi da ha w' j' c' hrow' hone'
    hE' hblk' hR' hentry' hi' da' ha' hg hg'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
