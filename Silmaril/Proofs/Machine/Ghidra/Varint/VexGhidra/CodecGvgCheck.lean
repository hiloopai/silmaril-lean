module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.CodecGvgKernel

/-! # Kernel-checked `G → V` and `G → V → G` admission + exact `IMark` check on `Codec.code` -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra

private def isSortedDisjointSpans (minPc : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (pc, sz) :: rest => minPc ≤ pc && 0 < sz && isSortedDisjointSpans (pc + sz) rest

private theorem isSortedDisjointSpans_ge {minPc : Nat} {xs : List (Nat × Nat)}
    (h : isSortedDisjointSpans minPc xs = true) :
    ∀ p ∈ xs, minPc ≤ p.1 := by
  induction xs generalizing minPc with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨pc, sz⟩
    simp only [isSortedDisjointSpans, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hle, hpos⟩, htl⟩
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hle
    · have := ih htl p hmem; omega

private theorem checkDistinctNat_of_sorted {minPc : Nat} {xs : List (Nat × Nat)}
    (h : isSortedDisjointSpans minPc xs = true) :
    checkDistinctNat (xs.map Prod.fst) = .ok () := by
  induction xs generalizing minPc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pc, sz⟩
    simp only [isSortedDisjointSpans, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨_, hpos⟩, htl⟩
    simp only [List.map_cons, checkDistinctNat]
    have hnot : ¬ (tl.map Prod.fst).contains pc = true := by
      intro hc
      rw [List.contains_iff_exists_mem_beq] at hc
      obtain ⟨x, hx, heq⟩ := hc
      have hxeq : x = pc := (by simpa using heq : pc = x).symm
      subst hxeq
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hge := isSortedDisjointSpans_ge htl p hp
      omega
    have hbf : (tl.map Prod.fst).contains pc = false := by
      cases h' : (tl.map Prod.fst).contains pc
      · rfl
      · exact False.elim (hnot h')
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact ih htl

private theorem checkNonOverlappingSpans_of_sorted {minPc : Nat} {xs : List (Nat × Nat)}
    (h : isSortedDisjointSpans minPc xs = true) :
    checkNonOverlappingSpans xs = .ok () := by
  induction xs generalizing minPc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pc, sz⟩
    simp only [isSortedDisjointSpans, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨_, _⟩, htl⟩
    unfold checkNonOverlappingSpans
    simp only [Except.bind, bind]
    have hge := isSortedDisjointSpans_ge htl
    suffices hloop : ∀ (ys : List (Nat × Nat)), (∀ p ∈ ys, pc + sz ≤ p.1) →
        (forIn (m := Except BridgeError) ys PUnit.unit fun x _ =>
          if (decide (pc < x.1 + x.2) && decide (x.1 < pc + sz)) = true then
            do throw (BridgeError.overlappingInstruction pc x.1); pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit by
      have h1 := hloop tl hge
      simp only [Except.bind, bind] at h1
      rw [h1]
      exact ih htl
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y rest ihy =>
      rcases y with ⟨pc2, sz2⟩
      have h1 : pc + sz ≤ pc2 := hys (pc2, sz2) (List.mem_cons.mpr (Or.inl rfl))
      have hcond : (decide (pc < pc2 + sz2) && decide (pc2 < pc + sz)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; omega
      simp only [List.forIn_cons, hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.bind, bind]
      exact ihy (fun p hp => hys p (List.mem_cons.mpr (Or.inr hp)))

private theorem codec_code_sorted_ok :
    isSortedDisjointSpans 0 (Codec.code.map fun i => (i.pc, i.size)) = true := by
  decide +kernel

private theorem codec_code_nonempty : Codec.code.isEmpty = false := by
  decide +kernel

private theorem mapM_gvgOneCodecOk : ∀ (xs : List Codec.Instr),
    xs.all gvgOneCodecOk = true →
    ∃ bs pkts,
      xs.mapM ghidraCodecInstrToVex = .ok bs ∧
      bs.map (·.address) = xs.map (·.pc) ∧
      bs.mapM vexBlockToGhidraCodecPacket = .ok pkts ∧
      (codecPacketsToInstrs pkts).map (·.pc) = xs.map (·.pc) ∧
      pkts.filterMap (fun p => p.retMark?.map (·.pc)) = [] ∧
      pkts.map (fun p => (p.entry, p.bodyMarks, p.retMark?)) =
        xs.map (fun i => (i.pc, [⟨i.pc, i.size⟩], none)) := by
  intro xs hall
  induction xs with
  | nil => exact ⟨[], [], rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hi, hrest⟩
    obtain ⟨bs, pkts, hbs, haddr, hpkts, hflat, hret, hmarks⟩ := ih hrest
    unfold gvgOneCodecOk at hi
    cases hb : ghidraCodecInstrToVex i with
    | error _ => simp [hb] at hi
    | ok b =>
      simp only [hb, Bool.and_eq_true, beq_iff_eq] at hi
      rcases hi with ⟨hbAddr, hpk⟩
      cases hp : vexBlockToGhidraCodecPacket b with
      | error _ => simp [hp] at hpk
      | ok p =>
        simp only [hp, Bool.and_eq_true, beq_iff_eq] at hpk
        rcases hpk with ⟨⟨⟨hpe, hpm⟩, hpr⟩, hpi⟩
        refine ⟨b :: bs, p :: pkts, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [List.mapM_cons, hb, hbs, pure, Except.pure, Except.bind, bind]
        · simp [hbAddr, haddr]
        · simp [List.mapM_cons, hp, hpkts, pure, Except.pure, Except.bind, bind]
        · change (p.instrs ++ codecPacketsToInstrs pkts).map (·.pc) = i.pc :: rest.map (·.pc)
          rw [List.map_append, hpi, hflat]; rfl
        · simp [hpr, hret]
        · simp [hpe, hpm, hpr, hmarks]

private theorem checkTargetsDisjoint_nil (ts : List Nat) :
    checkTargetsDisjoint [] ts = .ok () := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [checkTargetsDisjoint, ih]

private theorem checkBlocksTargetsDisjoint_nil (bs : List Vex.Raw.Block) :
    checkBlocksTargetsDisjoint [] bs = .ok () := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp [checkBlocksTargetsDisjoint, checkTargetsDisjoint_nil, ih, Except.bind, bind]

private theorem codecRoundTrip_GVG_of_props (prog : List Codec.Instr)
    (hne : prog.isEmpty = false)
    (hsort : isSortedDisjointSpans 0 (prog.map fun i => (i.pc, i.size)) = true)
    (hall : prog.all gvgOneCodecOk = true) :
    ∃ bs pkts,
      ghidraCodecToVex prog = .ok bs ∧
      vexToGhidraCodecPackets bs = .ok pkts ∧
      pkts.map (fun p => (p.entry, p.bodyMarks, p.retMark?)) =
        prog.map (fun i => (i.pc, [⟨i.pc, i.size⟩], none)) := by
  have hmapPc : prog.map (·.pc) = (prog.map fun i => (i.pc, i.size)).map Prod.fst := by
    simp [List.map_map, Function.comp]
  have hdist : checkDistinctNat (prog.map (·.pc)) = .ok () := by
    rw [hmapPc]; exact checkDistinctNat_of_sorted hsort
  have hspans : checkNonOverlappingSpans (prog.map fun i => (i.pc, i.size)) = .ok () :=
    checkNonOverlappingSpans_of_sorted hsort
  obtain ⟨bs, pkts, hbs, haddr, hpkts, hflat, hret, hmarks⟩ :=
    mapM_gvgOneCodecOk prog hall
  have hgv : ghidraCodecToVex prog = .ok bs := by
    unfold ghidraCodecToVex
    simp [hne, hdist, hspans, hbs, Except.bind, bind]
  have hbsNe : bs.isEmpty = false := by
    have hlen : bs.length = prog.length := by
      have := congrArg List.length haddr; simpa using this
    cases hbsNil : bs with
    | nil =>
      rw [hbsNil] at hlen
      have : prog.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hlen.symm
      rw [this] at hne; cases hne
    | cons _ _ => rfl
  have hvg : vexToGhidraCodecPackets bs = .ok pkts := by
    unfold vexToGhidraCodecPackets
    simp [hbsNe, haddr, hdist, hpkts, hflat, hret, checkTargetsDisjoint_nil,
      checkBlocksTargetsDisjoint_nil, Except.bind, bind, pure, Except.pure]
  exact ⟨bs, pkts, hgv, hvg, hmarks⟩

/-- Kernel-checked admission and exact single-instruction `IMark` preservation for
`Codec.code` (all 194 instructions) through `ghidraCodecToVex` (`G → V`) and
`vexToGhidraCodecPackets` (`G → V → G`). -/
theorem codecRoundTrip_GVG_checked :
    ∃ bs pkts,
      ghidraCodecToVex Codec.code = .ok bs ∧
      vexToGhidraCodecPackets bs = .ok pkts ∧
      pkts.map (fun p => (p.entry, p.bodyMarks, p.retMark?)) =
        Codec.code.map (fun i => (i.pc, [⟨i.pc, i.size⟩], none)) :=
  codecRoundTrip_GVG_of_props Codec.code codec_code_nonempty codec_code_sorted_ok codec_code_all_gvgOneOk

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
