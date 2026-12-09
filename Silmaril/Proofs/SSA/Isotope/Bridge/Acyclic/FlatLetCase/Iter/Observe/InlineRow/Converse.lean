module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Converse

/-! # Proofs: the observational converse with one inlined row -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem opFree_segL {m : Nat} (f : Flat Φ (1 + exits) m) (h : Flat.opFree f = true) : opFree (segL f) = true := by
  induction f with
  | br i a =>
    simp only [Flat.opFree] at h
    simp only [segL]
    split <;> simp [opFree, opFree_injL _ _ h, h]
  | let₁ a b ih =>
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [segL, opFree, h.1, ih h.2]
  | let₂ a b ih =>
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [segL, opFree, h.1, ih h.2]
  | case e l r ihl ihr =>
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [segL, opFree, h.1.1, ihl h.1.2, ihr h.2]

/-- A syntactic one-request segment is a one-request phase. -/
theorem segD_step (hvis : ∀ f : Φ, ¬ IsPure pe f) {A M : Ty α} {s : Flat Φ (1 + exits) 1}
    (w : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) s) (hs : oneRequestBlock s = true)
    (dflt : CVal α Φ A → CVal α Φ (.coprod PB M)) : PhaseOneStep pe w.segD := by
  match s, w, hs with
  | .let₁ (.op f x) k, w, hs =>
    simp only [oneRequestBlock, Bool.and_eq_true] at hs
    exact phaseOneStep_shape hvis w.segD hs.1 (opFree_segL k hs.2) dflt

theorem phaseOneStep_castLD {A T : Ty α} {t : LTm 1} : ∀ {T' : Ty α} (e : T = T')
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t T), PhaseOneStep pe d → PhaseOneStep pe (castLD e d)
  | _, rfl, _, h => h

/-- The swap, on values. -/
def swapV {A C : Ty α} (s : CVal α Φ (.coprod A C)) : CVal α Φ (.coprod C A) := Sum.elim Sum.inr Sum.inl s

/-- The run of a post-composed phase. -/
theorem mrun_postD {A B C X : Ty α} {t : LTm 1} (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc X) t (.coprod B (.coprod A C)))
    {req : CVal α Φ X → CCall α Φ} {K : CVal α Φ X → CEvent α Φ → CVal α Φ (.coprod B (.coprod A C))} (x : CVal α Φ X)
    (hx : mrun M d (env₀.snoc x) = oneExchange req K x) :
    mrun M (postD d) (env₀.snoc x) =
      oneExchange req (fun x e => (Sum.map id swapV (K x e) : CVal α Φ (.coprod B (.coprod C A)))) x := by
  simp only [mrun] at hx
  simp only [mrun, postD, swapD, LetCase.LocallyNameless.Derivation.denote]
  rw [hx]
  simp only [oneExchange, bind_assoc, pure_bind]
  refine bind_congr fun y => ?_
  rcases K x ⟨(req x).generator, (req x).argument, y⟩ with b | a | c
  · rfl
  · exact (pure_bind _ _).trans rfl
  · exact (pure_bind _ _).trans rfl

/-- Post-composition with the swap keeps one exchange. -/
theorem postD_step {A B C X : Ty α} {t : LTm 1}
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc X) t (.coprod B (.coprod A C))) (h : PhaseOneStep pe d) :
    PhaseOneStep pe (postD d) := by
  obtain ⟨req, K, hK⟩ := h
  exact ⟨req, _, fun ch x => mrun_postD _ d x (hK ch x)⟩

variable {n : Nat} {R : Fin (n + 1) → Ty α}

/-- The other rows' dispatch is one exchange when they are one-request blocks. -/
theorem tailD_step (hvis : ∀ f : Φ, ¬ IsPure pe f) {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D)
    (hblk : ∀ j : Fin n, oneRequestBlock (g.block j.succ) = true) (dflt : CVal α Φ (flatTy R D)) :
    PhaseOneStep pe (tailD w) := by
  obtain ⟨req, K, h⟩ := oneExAt_dispLD (Φ := Φ) (pe := pe) (T := flatTy R D) (List.ofFn fun i : Fin n => R i.succ)
    (fun i h k => underIterL k (flatL (g.block ⟨i + 1, by simp at h; omega⟩)))
    (fun i h xs => castCtxLD (by simp) (underIterLD (w.block ⟨i + 1, by simp at h; omega⟩).letD xs))
    (fun i hi xs => by
      refine oneExAt_castCtx _ _ ?_
      have hj := hblk ⟨i, by simpa using hi⟩
      obtain ⟨rq, Kq, hq⟩ := phaseOneStep_block hvis (g.block ⟨i + 1, by simp at hi; omega⟩)
        (w.block ⟨i + 1, by simp at hi; omega⟩).letD hj fun _ => dflt
      exact ⟨rq, Kq, fun ch ρ v => (mrun_underIterLD _ _ xs ρ v).trans (hq ch v)⟩) []
  exact ⟨req, K, fun ch s => h ch env₀ s⟩

/-- **The phase witnesses survive**, for the passive rows, the designated
row's segments and its last phase. -/
theorem RowChain.steps (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB)) :
    ∀ {A : Ty α} (c : RowChain Φ R D A), c.OneRequest → c.pchain.Steps pe ∧ PhaseOneStep pe (lastD c)
  | _, .last w, h =>
    ⟨trivial, postD_step _ (phaseOneStep_castLD _ _
      (phaseOneStep_block hvis _ w.letD h.2 fun _ => .inl (Classical.choice hD)))⟩
  | _, .cons _ w rest, h =>
    have ih := RowChain.steps hvis hD rest ⟨fun s hs => h.1 s (by simp [RowChain.mids, hs]), h.2⟩
    ⟨⟨segD_step hvis w (h.1 _ (by simp [RowChain.mids])) fun _ => .inl (Classical.choice hD), ih.1⟩, ih.2⟩

omit [HasEff Φ ε] in
theorem RowChain.pchain_enum : ∀ {A : Ty α} (c : RowChain Φ R D A), c.Enum → c.pchain.Enum
  | _, .last _, _ => trivial
  | _, .cons _ _ rest, h => ⟨h.1, RowChain.pchain_enum rest h.2⟩

theorem RowChain.mrun_entryD : ∀ {A : Ty α} (c : RowChain Φ R D A) {X : Ty α} {t : LTm 0} (d : LDer BoundCtx.nil t X)
    {s : CVal α Φ X}, (∀ ch, mrun (choiceModel pe ch) d env₀ = pure s) →
    ∃ s' : CVal α Φ (c.pchain.state X), ∀ ch, mrun (choiceModel pe ch) (c.entryD d) env₀ = pure s'
  | _, .last _, _, _, _, s, h => ⟨s, h⟩
  | _, .cons M _ rest, _, _, d, s, h => by
    refine RowChain.mrun_entryD rest (.inl (B := M) d) (s := .inl s) fun ch => ?_
    have hc := h ch
    simp only [mrun] at hc
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl

theorem mrun_swapEntry {A C : Ty α} {t : LTm 0} (d : LDer BoundCtx.nil t (.coprod A C)) {s : CVal α Φ (.coprod A C)}
    (h : ∀ ch, mrun (choiceModel pe ch) d env₀ = pure s) (ch : Choice α Φ) :
    mrun (choiceModel pe ch) (.let₁ d swapD) env₀ = pure (swapV s) := by
  have hc := h ch
  simp only [mrun] at hc
  simp only [mrun, swapD, LetCase.LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  rcases s with a | c
  · exact (pure_bind _ _).trans ((pure_bind _ _).trans rfl)
  · exact (pure_bind _ _).trans ((pure_bind _ _).trans rfl)

theorem mrun_castLD {X : Ty α} {t : LTm 0} : ∀ {X' : Ty α} (e : X = X') (d : LDer BoundCtx.nil t X),
    (∃ s : CVal α Φ X, ∀ ch, mrun (choiceModel pe ch) d env₀ = pure s) →
    ∃ s : CVal α Φ X', ∀ ch, mrun (choiceModel pe ch) (castLD e d) env₀ = pure s
  | _, rfl, _, h => h

/-- The split loop's entry runs to a fixed state. -/
theorem rowEntry_run (c : RowChain Φ R D (R 0))
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hi : i.val < n + 1) (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩))
    {v : CVal α Φ (R ⟨i.val, hi⟩)} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) :
    ∃ s : CVal α Φ (c.pchain.state (.coprod (tailTy R) (R 0))), ∀ ch,
      mrun (choiceModel pe ch)
        (c.entryD (.let₁ (castLD (packed_succ R) (injLD i.val (Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl) da)) swapD))
        env₀ = pure s := by
  obtain ⟨s₀, h₀⟩ := mrun_castLD (pe := pe) (packed_succ R) _
    (mrun_injLD (pe := pe) i.val (Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl) da ha)
  exact RowChain.mrun_entryD c _ (mrun_swapEntry _ h₀)

variable [DecidableEq α] {n' : Nat} {R' : Fin (n' + 1) → Ty α}

/-- **Observational converse with one inlined row per graph.** -/
theorem rowGraph_regionValidity_iff_obs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB))
    {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D) (c : RowChain Φ R D (R 0))
    (hrow : g.block 0 = c.code) (hone : c.OneRequest) (hE : c.Enum)
    (hblk : ∀ j : Fin n, oneRequestBlock (g.block j.succ) = true) (hR : ∀ j, IsEnum (R j))
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n + 1)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {g' : FiniteCFG Φ (n' + 1) exits 0} (w' : Witness g' BoundCtx.nil R' D) (c' : RowChain Φ R' D (R' 0))
    (hrow' : g'.block 0 = c'.code) (hone' : c'.OneRequest) (hE' : c'.Enum)
    (hblk' : ∀ j : Fin n', oneRequestBlock (g'.block j.succ) = true) (hR' : ∀ j, IsEnum (R' j))
    {i' : Fin ((n' + 1) + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n' + 1)
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [w.regionValidity_iff_iterAbortEquiv pe w' hg hg']
  constructor
  · intro h ch htot
    exact w.region_obs_eq_of_abortEquiv htot w' h env₀
  · intro h
    have dflt : CVal α Φ (flatTy R D) := .inl (Classical.choice hD)
    have dflt' : CVal α Φ (flatTy R' D) := .inl (Classical.choice hD)
    obtain ⟨hs, hq⟩ := c.steps hvis hD hone
    obtain ⟨hs', hq'⟩ := c'.steps hvis hD hone'
    have hr := postD_step _ (phaseOneStep_castLD (pe := pe) (by rw [flatTy, packed_succ]; rfl) _
      (tailD_step hvis w hblk dflt))
    have hr' := postD_step _ (phaseOneStep_castLD (pe := pe) (by rw [flatTy, packed_succ]; rfl) _
      (tailD_step hvis w' hblk' dflt'))
    obtain ⟨req, K, hK⟩ := PChain.steps_splitD c.pchain hs (passiveD w) (lastD c) hr hq
    obtain ⟨req', K', hK'⟩ := PChain.steps_splitD c'.pchain hs' (passiveD w') (lastD c') hr' hq'
    obtain ⟨s₀, hs₀⟩ := rowEntry_run c hi da ha
    obtain ⟨s₀', hs₀'⟩ := rowEntry_run c' hi' da' ha'
    have hX := PChain.enum_state c.pchain (RowChain.pchain_enum c hE)
      (.coprod (isEnum_packed_ofFn (fun j : Fin n => R j.succ) fun j => hR j.succ) (hR 0))
    have hX' := PChain.enum_state c'.pchain (RowChain.pchain_enum c' hE')
      (.coprod (isEnum_packed_ofFn (fun j : Fin n' => R' j.succ) fun j => hR' j.succ) (hR' 0))
    have E := rowGraph_equiv_split (pe := pe) w c hrow hentry hi da
    have E' := rowGraph_equiv_split (pe := pe) w' c' hrow' hentry' hi' da'
    have DT := IDer.iter (Morphism.CaseIter.derivation
        (c.entryD (.let₁ (castLD (packed_succ R) (injLD i.val (Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl) da)) swapD)))
      (Morphism.CaseIter.derivation (PChain.splitD (passiveD w) c.pchain (lastD c)))
    have DT' := IDer.iter (Morphism.CaseIter.derivation
        (c'.entryD (.let₁ (castLD (packed_succ R') (injLD i'.val (Positional.Iter.ofFn_at R' ⟨i'.val, hi'⟩ rfl) da'))
          swapD)))
      (Morphism.CaseIter.derivation (PChain.splitD (passiveD w') c'.pchain (lastD c')))
    have o₁ := obsRuns_of_abortEquiv DT w.graphD (.equiv E.symm)
    have o₂ := obsRuns_of_abortEquiv w'.graphD DT' (.equiv E')
    have hobs : ObsRuns pe BoundCtx.nil
        (.iter (Morphism.CaseIter.embed (rowEntry c.mids.length (injL i.val a)))
          (Morphism.CaseIter.embed (PChain.splitTm (postL (tailL g R)) c.pchain (postL (flatL c.lastSeg)))))
        (.iter (Morphism.CaseIter.embed (rowEntry c'.mids.length (injL i'.val a')))
          (Morphism.CaseIter.embed (PChain.splitTm (postL (tailL g' R')) c'.pchain (postL (flatL c'.lastSeg))))) PB := by
      intro ch htot ρ hρ
      have e : ρ = env₀ := funext fun j => j.elim0
      subst e
      refine (o₁ ch htot env₀ hρ).trans (Eq.trans ?_ (o₂ ch htot env₀ hρ))
      rw [obs_runTm_graphTm, obs_runTm_graphTm]
      exact h ch htot
    have T := iter_abortEquiv_of_obsRuns_oneStep (req := req) (K := K) (req' := req') (K' := K') hvis hX hX'
      (c.entryD (.let₁ (castLD (packed_succ R) (injLD i.val (Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl) da)) swapD))
      (c'.entryD (.let₁ (castLD (packed_succ R') (injLD i'.val (Positional.Iter.ofFn_at R' ⟨i'.val, hi'⟩ rfl) da'))
        swapD))
      (PChain.splitD (passiveD w) c.pchain (lastD c)) (PChain.splitD (passiveD w') c'.pchain (lastD c'))
      hs₀ hs₀' hK hK' hobs
    have A₁ : LetIter.LocallyNameless.AbortEquiv pe Γ₀ BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed (rowEntry c.mids.length (injL i.val a)))
          (Morphism.CaseIter.embed (PChain.splitTm (postL (tailL g R)) c.pchain (postL (flatL c.lastSeg))))) PB :=
      .equiv E
    exact A₁.trans (T.trans (.equiv E'.symm))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
