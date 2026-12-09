module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm

/-! # Selected live-outs when attachment permutes the register layout

#8322 and #8365 assume that the source's register support is the live-out
table's support, in the same order (`hsupp`). This lifts the order part of
that premise. The source may be typed in its own layout `regsS`, which is a
permutation of the live-out table's layout `regs`: the same names and declared
types, in another order (`regsS.Perm regs`). That is the case when an early
exit reads a selected register that the source reads only later. A
register support that actually gains a new name or input is not covered.

**Explicit packet permutations.**
- `permIdx L L'`: the position map between two layouts. On duplicate-free
  layouts it keeps names and declared types (`getElem_permIdx'`), and
  `permIdx L L'` and `permIdx L' L` are inverse (`permIdx_permIdx'`).
- `permEnv`: entry packets, read in the other layout. The two directions are
  inverse (`permEnv_permEnv'`).
- **Entry packets line up**: a store matches a packet iff it matches the
  permuted packet (`storeMatches_permEnv'`). Quantifying over entry packets
  and matching stores is layout-independent (`forall_storeMatches_perm'`).

**Typed transport by name.**
- A packet is typed at a layout iff each register has its declared type
  (`packTyOf_perm'`).
- Lookups, contexts, declarations and the exit invariant ignore the order
  (`lookup_perm'`, `liveInvD_perm'`).
- `attach_typed_perm'`: the live-out table is typed in layout `regs`, from a
  source typed in layout `regsS` and the exit invariant. The transformed
  table is not rechecked.
- **Per-label typed rows line up**:
  - row `j` of the live-out table has the label of source row `j`
    (`compile_attach_labels'`);
  - its packet component `i` is the source layout's component
    `permIdx regs regsS i` (`argsR_attach_perm'`, `map_snd_permIdx'`).

**The iff**:
- `LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_perm` is
  #8365's iff with ranked silent rows and per-exit live-outs. It needs only
  `hsuppS` (the source's support is `regsS`) and `regsS.Perm regs`.
- `…_permS` states it with entry packets in the source's own layout.
- **Observations line up**: `choiceObsLive` reads registers by name. Each
  exit's selected tuple keeps its declared order (`fields`), and the exit
  signature `liveD exits D fields` is unchanged.

**Not covered.** Supports that the live-out reads extend with a new register
(a new initial input), unranked silent cycles, and native RTL refinement.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase (packL argRowTy RepairedRegionValidity isUC)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

section Packets

variable {V : Type 1} [DecidableEq V] {α Φ : Type} [DecidableEq α] [HasTy Φ (Ty α)]

omit [HasTy Φ (Ty α)] in
/-- `permIdx` keeps the register: name and declared type. -/
theorem getElem_permIdx' (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (i : Fin (L.map Prod.fst).length) :
    L'[(permIdx L L' h i).val]'(by simpa using (permIdx L L' h i).isLt) = L[i.val]'(by simpa using i.isLt) :=
  getElem_permIdx L L' h i

omit [HasTy Φ (Ty α)] in
/-- **The position maps are inverse.** -/
theorem permIdx_permIdx' (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (h' : ∀ x ∈ L', x ∈ L)
    (hn : L.Nodup) (i : Fin (L.map Prod.fst).length) : permIdx L' L h' (permIdx L L' h i) = i :=
  permIdx_permIdx L L' h h' hn i

omit [HasTy Φ (Ty α)] in
/-- **The packet permutations are inverse.** -/
theorem permEnv_permEnv' {L L' : List (V × Ty α)} (h : ∀ x ∈ L', x ∈ L) (h' : ∀ x ∈ L, x ∈ L') (hn : L.Nodup)
    (ρ : BoundEnv (CVal α Φ) (regsβ L)) : permEnv L' L h' (permEnv L L' h ρ) = ρ :=
  permEnv_permEnv h h' hn ρ

omit [HasTy Φ (Ty α)] in
/-- **Entry packets line up.** -/
theorem storeMatches_permEnv' {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (ρ : BoundEnv (CVal α Φ) (regsβ L)) (store : V → Value (ULift.{1} (RAtom α Φ))) :
    StoreMatches L ρ store ↔ StoreMatches L' (permEnv L L' (fun _ hx => hp.mem_iff.mpr hx) ρ) store :=
  storeMatches_permEnv hp hn ρ store

omit [HasTy Φ (Ty α)] in
/-- **Quantifying over entry packets is layout-independent.** -/
theorem forall_storeMatches_perm' {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (Q : (V → Value (ULift.{1} (RAtom α Φ))) → (V → Value (ULift.{1} (RAtom α Φ))) → Prop) :
    (∀ ρ : BoundEnv (CVal α Φ) (regsβ L), ∀ store store', StoreMatches L ρ store → StoreMatches L ρ store' →
      Q store store') ↔
    (∀ ρ : BoundEnv (CVal α Φ) (regsβ L'), ∀ store store', StoreMatches L' ρ store → StoreMatches L' ρ store' →
      Q store store') :=
  forall_storeMatches_perm hp hn Q

omit [HasTy Φ (Ty α)] in
/-- **Packet types permute.** -/
theorem map_snd_permIdx' (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') :
    L.map Prod.snd = List.ofFn fun i : Fin (L.map Prod.fst).length =>
      (L'[(permIdx L L' h i).val]'(by simpa using (permIdx L L' h i).isLt)).2 :=
  map_snd_permIdx L L' h

end Packets

section Typing

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

omit [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Lookup by name ignores the layout order.** -/
theorem lookup_perm' {β : Type} {L L' : List (V × β)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup) (x : V) :
    L.lookup x = L'.lookup x :=
  lookup_perm hp hn x

omit [DecidableEq V] [DecidableEq K] [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Packet typing by name.** -/
theorem packTyOf_perm' (Γ : TyCtx V α) {L L' : List (V × Ty α)} (hp : L.Perm L') :
    packTyOf Γ (L.map Prod.fst) = some (packL (L.map Prod.snd)) ↔
      packTyOf Γ (L'.map Prod.fst) = some (packL (L'.map Prod.snd)) :=
  packTyOf_perm Γ hp

/-- The exit invariant ignores the layout order. -/
theorem liveInvD_perm' {source : CFG V K Φ} {L L' : List (V × Ty α)} (hp : L.Perm L') (hn : (L.map Prod.fst).Nodup)
    (ptys : K → Ty α) (fields : K → List (V × Ty α)) (ann : V → Option (Ty α)) :
    liveInvD source L ptys fields ann = liveInvD source L' ptys fields ann :=
  liveInvD_perm hp hn ptys fields ann

/-- **The live-out table's typing, by name**, from a source typed in its own
layout. -/
theorem attach_typed_perm' {source : CFG V K Φ} {regs regsS : List (V × Ty α)} {p : V} {exits : List K}
    {D : Fin exits.length → Ty α} {fields : K → List (V × Ty α)} {ptys : K → Ty α} {ann : V → Option (Ty α)}
    (hparam : ∀ item ∈ source.blocks, item.2.param = p)
    (hregsA : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) source)).filter
      (fun reg => decide (reg ≠ p)) = regs.map Prod.fst)
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hp : regsS.Perm regs) (hn : (regsS.map Prod.fst).Nodup)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hinv : liveInvD source regsS ptys fields ann = true) :
    argsTypedD (attach (liveNames fields) source) exits regs ptys (liveD exits D fields) ann = true :=
  attach_typed_perm hparam hregsA hsuppS hp hn hty hinv

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **The live-out table has the source's rows, label by label.** -/
theorem compile_attach_labels' (names : K → List V) (g : CFG V K Φ) :
    (CFG.Cyclic.Versioning.compile (attach names g)).blocks.map Prod.fst =
      (CFG.Cyclic.Versioning.compile g).blocks.map Prod.fst :=
  compile_attach_labels names g

end Typing

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs regsS regsS' : List (V × Ty α)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Per-label typed rows line up.** -/
theorem argsR_attach_perm' (names : K → List V) (source : CFG V K Φ) (regs regsS : List (V × Ty α))
    (h : ∀ x ∈ regs, x ∈ regsS) (ptys : K → Ty α)
    (j : Fin (CFG.Cyclic.Versioning.compile (attach names source)).blocks.length) :
    argsR (attach names source) regs ptys j =
      argRowTy (ptys ((CFG.Cyclic.Versioning.compile source).blocks[j.val]'(by
          simpa [CFG.Cyclic.Versioning.compile, attach] using j.isLt)).1)
        (List.ofFn fun i : Fin (regs.map Prod.fst).length =>
          (regsS[(permIdx regs regsS h i).val]'(by simpa using (permIdx regs regsS h i).isLt)).2) :=
  argsR_attach_perm names source regs regsS h ptys j

/-- **Compiled validity with selected live-outs, ranked silent rows and a
permuted layout**, in the live-out table's layout `regs`. -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_perm (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : regsS.Perm regs) (hp' : regsS'.Perm regs) (hT : ∀ T ∈ regsS.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys fields ann = true) (hinv' : liveInvD source' regsS' ptys fields ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source)).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source')).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) source) exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) source') exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn (liveD exits D fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn (liveD exits D fields))) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regs)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        StoreMatches (entryIns p P regs) ρ store → StoreMatches (entryIns p P regs) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_perm_proof hvis fields S S' hp hp' hT hP hP' P he he'
    ann ann' hsuppS hsuppS' hty hty' hinv hinv' accepted accepted' hg hg'

/-- **The same iff, with entry packets in the source's own layout.** -/
theorem LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_permS (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {source source' : CFG V K Φ} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    {exits : List K} {D : Fin exits.length → Ty α} (fields : K → List (V × Ty α))
    (S : LiveSilentSource V K Φ source regs p rank E (liveNames fields))
    (S' : LiveSilentSource V K Φ source' regs p rank' E' (liveNames fields))
    (hp : regsS.Perm regs) (hp' : regsS'.Perm regs) (hT : ∀ T ∈ regsS.map Prod.snd, isUC T = true)
    {ptys : K → Ty α} (hP : ∀ item ∈ source.blocks, isUC (ptys item.1) = true)
    (hP' : ∀ item ∈ source'.blocks, isUC (ptys item.1) = true)
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (ann ann' : V → Option (Ty α))
    (hsuppS : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regsS.map Prod.fst)
    (hsuppS' : (CFG.Cyclic.Versioning.registers source').filter (fun reg => decide (reg ≠ p)) = regsS'.map Prod.fst)
    (hty : argsTypedD source exits regsS ptys D ann = true) (hty' : argsTypedD source' exits regsS' ptys D ann' = true)
    (hinv : liveInvD source regsS ptys fields ann = true) (hinv' : liveInvD source' regsS' ptys fields ann' = true)
    {g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source)).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile (attach (liveNames fields) source')).blocks.length
      exits.length ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) source) exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) source') exits
      (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn (liveD exits D fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn (liveD exits D fields))) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      ∀ ρ : BoundEnv (CVal α Φ) (regsβ (entryIns p P regsS)),
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        StoreMatches (entryIns p P regsS) ρ store → StoreMatches (entryIns p P regsS) ρ store' →
        choiceObsLive pe ch source exits (liveNames fields) store (packedExitType (List.ofFn (liveD exits D fields))) =
          choiceObsLive pe ch source' exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits D fields))) :=
  LiveSilentSource.compiledRegionValidity_iff_choiceObsLive_permS_proof hvis fields S S' hp hp' hT hP hP' P he he'
    ann ann' hsuppS hsuppS' hty hty' hinv hinv' accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat
