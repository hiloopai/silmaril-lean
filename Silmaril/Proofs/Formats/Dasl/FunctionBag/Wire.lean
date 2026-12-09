module

public import Silmaril.Formats.Dasl.FunctionBag.Wire.Defs
public import Silmaril.Formats.Dasl.FunctionBag.Thms
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms

public section

namespace Silmaril.Proofs.Formats.Dasl.FunctionBag.Wire

open Silmaril.Formats
open Silmaril.Formats.Cbor
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Wire

theorem bdaslCid_val_length (cid : Dasl.Wire.BdaslCid) : cid.val.length = 36 := by
  have h := cid.property
  dsimp only [Drisl.CidProfile.accepts, Drisl.cidOk, Drisl.LinkRule.bdasl] at h
  rcases hval : cid.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [hval] at h
  · simp [hval] at h
  · simp [hval] at h
  · simp [hval] at h
  · rw [hval] at h
    by_cases hb0 : b0 = 1
    · subst hb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at h
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hpair⟩, hrest⟩ := h
      rcases hpair with ⟨_, hlen32⟩ | ⟨_, hlen32⟩ <;> simp [hrest, hlen32]
    · have hfalse : Drisl.cidOk .exact .bdasl (0 :: b0 :: b1 :: b2 :: b3 :: rest) = false := by
        unfold Drisl.cidOk
        split
        · rename_i codec code len rest' heq
          injection heq with _ heq2
          injection heq2 with hb0eq
          exact absurd hb0eq hb0
        · rfl
      exact absurd (hfalse.symm.trans h) (by decide)

theorem bdasl_obj_blob_disjoint (cid : Dasl.Wire.BdaslCid) :
    ¬ (Dasl.Wire.Profile.bdasl.objectName cid = true ∧ bdaslBlobName cid = true) := by
  rintro ⟨hobj, hblob⟩
  simp only [Dasl.Wire.Profile.bdasl, bdaslBlobName, Dasl.Wire.linkSupported, beq_iff_eq] at hobj hblob
  have heq : (0x71 : UInt8) = 0x55 := Option.some.inj (hobj.symm.trans hblob)
  exact (by decide : (0x71 : UInt8) ≠ 0x55) heq

theorem casOfBdasl_disjoint_domains (readBytes : ByteReader Dasl.Wire.BdaslCid) :
    (casOfBdasl readBytes).toDaslStore.DisjointDomains := by
  intro cid tree bytes hobj hblob
  unfold CasStore.toDaslStore casOfBdasl casOfWireProfile at hobj hblob
  dsimp only at hobj hblob
  split at hobj
  · split at hblob
    · exact bdasl_obj_blob_disjoint cid ⟨‹_›, ‹_›⟩
    · cases hblob
  · cases hobj

theorem casOfBdasl_readObj_raw_invalid (readBytes : ByteReader Dasl.Wire.BdaslCid)
    {cid : Dasl.Wire.BdaslCid} (hraw : bdaslBlobName cid = true) :
    (casOfBdasl readBytes).readObj cid = .invalidWire := by
  have hnot : Dasl.Wire.Profile.bdasl.objectName cid = false := by
    cases h : Dasl.Wire.Profile.bdasl.objectName cid with
    | false => rfl
    | true => exact (bdasl_obj_blob_disjoint cid ⟨h, hraw⟩).elim
  simp [casOfBdasl, casOfWireProfile, hnot]

theorem casOfBdasl_readBlob_obj_invalid (readBytes : ByteReader Dasl.Wire.BdaslCid)
    {cid : Dasl.Wire.BdaslCid} (hobj : Dasl.Wire.Profile.bdasl.objectName cid = true) :
    (casOfBdasl readBytes).readBlob cid = .invalidWire := by
  have hnot : bdaslBlobName cid = false := by
    cases h : bdaslBlobName cid with
    | false => rfl
    | true => exact (bdasl_obj_blob_disjoint cid ⟨hobj, h⟩).elim
  simp [casOfBdasl, casOfWireProfile, hnot]

theorem emitModel_bdasl_encodable_ofList {xs : List (Drisl.OrderedATProto (Link Dasl.Wire.BdaslCid))}
    (h : ∀ x ∈ xs, (Drisl.emitModel Drisl.i64Cbor Dasl.Wire.bdaslCidCodec true x).Encodable) :
    ListEncodable (Drisl.emitModel Drisl.i64Cbor Dasl.Wire.bdaslCidCodec true (RawSyn.ofList xs)) := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    exact ⟨h hd List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem emitModel_bdasl_canonicalItems_ofList
    {xs : List (Drisl.OrderedATProto (Link Dasl.Wire.BdaslCid))}
    (h : ∀ x ∈ xs, Drisl.canonicalMaps (Drisl.emitModel Drisl.i64Cbor Dasl.Wire.bdaslCidCodec true x) = true) :
    Drisl.canonicalItems (Drisl.emitModel Drisl.i64Cbor Dasl.Wire.bdaslCidCodec true (RawSyn.ofList xs)) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp [RawSyn.ofList, Drisl.emitModel, Drisl.canonicalItems,
      h hd List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem canonicalBdaslModel_encodable_and_maps :
    ∀ (tree : Shallow Dasl.Wire.BdaslCid), smallNoDictB tree = true →
      (Dasl.Wire.canonicalBdaslModel tree).Encodable ∧
        Drisl.canonicalMaps (Dasl.Wire.canonicalBdaslModel tree) = true
  | .ref (.obj cid), _ => by
    refine ⟨⟨by decide, ?_⟩, rfl⟩
    change (0 :: cid.val).length < 2 ^ 64
    rw [List.length_cons, bdaslCid_val_length cid]
    decide
  | .ref (.blob cid), _ => by
    refine ⟨⟨by decide, ?_⟩, rfl⟩
    change (0 :: cid.val).length < 2 ^ 64
    rw [List.length_cons, bdaslCid_val_length cid]
    decide
  | .obj e _, _ | .blob e _, _ => e.elim
  | .i64 bits, _ => by
    have h1 := Int64.le_toInt bits.toInt64
    have h2 := Int64.toInt_lt bits.toInt64
    unfold Dasl.Wire.canonicalBdaslModel Drisl.emitModel Drisl.emitLeaf Dasl.Wire.toOrdered Drisl.i64Cbor
    dsimp only
    cases hint : bits.toInt64.toInt with
    | ofNat n =>
      rw [hint] at h2
      have h2' : (n : Int) < 2 ^ 63 := h2
      refine ⟨?_, rfl⟩
      change n < 2 ^ 64
      omega
    | negSucc n =>
      rw [hint] at h1
      have h1' : -(2 ^ 63 : Int) ≤ -(↑n + 1 : Int) := h1
      refine ⟨?_, rfl⟩
      change n < 2 ^ 64
      omega
  | .bytes bs, h => by
    refine ⟨?_, rfl⟩
    have hlt : bs.size < 2 ^ 64 := of_decide_eq_true h
    change bs.data.toList.length < 2 ^ 64
    rw [Array.length_toList]
    exact hlt
  | .string s, h => by
    refine ⟨?_, rfl⟩
    have hlt : s.utf8ByteSize < 2 ^ 64 := of_decide_eq_true h
    change s.toUTF8.data.toList.length < 2 ^ 64
    rw [Array.length_toList]
    exact hlt
  | .bool b, _ => by
    cases b
    · exact ⟨by change 20 < 24 ∨ (32 ≤ 20 ∧ 20 < 256); decide, rfl⟩
    · exact ⟨by change 21 < 24 ∨ (32 ≤ 21 ∧ 21 < 256); decide, rfl⟩
  | .null, _ => ⟨by change 22 < 24 ∨ (32 ≤ 22 ∧ 22 < 256); decide, rfl⟩
  | .list len children, h => by
    simp only [smallNoDictB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hlen, hch⟩ := h
    unfold Dasl.Wire.canonicalBdaslModel Drisl.emitModel Dasl.Wire.toOrdered
    have hlenEmit : (Drisl.emitModel (index := .arr) Drisl.i64Cbor Dasl.Wire.bdaslCidCodec true
        (RawSyn.ofList (List.ofFn fun i => Dasl.Wire.toOrdered (children i)))).length = len := by
      have haux : ∀ (xs : List (Drisl.OrderedATProto (Link Dasl.Wire.BdaslCid))),
          (Drisl.emitModel (index := .arr) Drisl.i64Cbor Dasl.Wire.bdaslCidCodec true (RawSyn.ofList xs)).length = xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons hd tl ih => simp [RawSyn.ofList, Drisl.emitModel, ih]
      rw [haux, List.length_ofFn]
    refine ⟨⟨?_, emitModel_bdasl_encodable_ofList ?_⟩, ?_⟩
    · rw [hlenEmit]; exact hlen
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (canonicalBdaslModel_encodable_and_maps (children i) (hch i (List.mem_finRange i))).1
    · change Drisl.canonicalItems _ = true
      apply emitModel_bdasl_canonicalItems_ofList
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (canonicalBdaslModel_encodable_and_maps (children i) (hch i (List.mem_finRange i))).2
  | .dict _ _, h => by simp [smallNoDictB] at h

theorem allBdaslLinksSupportedB_sound :
    ∀ (tree : Shallow Dasl.Wire.BdaslCid), allBdaslLinksSupportedB tree = true →
      ∀ l ∈ tree.directLinks, Dasl.Wire.linkSupported l = true
  | .ref link, h, l, hl => by
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map,
      Set.mem_singleton_iff, id_eq] at hl
    subst hl
    exact h
  | .obj e _, _, _, _ | .blob e _, _, _, _ => e.elim
  | .i64 _, _, _, hl | .bytes _, _, _, hl | .string _, _, _, hl | .bool _, _, _, hl | .null, _, _, hl => by
    simp [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map] at hl
  | .list len children, h, l, hl => by
    simp only [allBdaslLinksSupportedB, List.all_eq_true] at h
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map,
      Set.mem_ofPred_eq] at hl
    obtain ⟨i, hi⟩ := hl
    exact allBdaslLinksSupportedB_sound (children i) (h i (List.mem_finRange i)) l hi
  | .dict _ _, h, _, _ => by simp [allBdaslLinksSupportedB] at h

theorem bdasl_roundtrip_pair (tree : Shallow Dasl.Wire.BdaslCid)
    (hsmall : smallNoDictB tree = true)
    (hlinks : allBdaslLinksSupportedB tree = true) :
    Dasl.Wire.Profile.bdasl.render? tree = some (bdaslBytes tree) ∧
      Dasl.Wire.Profile.bdasl.parse? (bdaslBytes tree) = some tree := by
  have ⟨hbound, hord⟩ := canonicalBdaslModel_encodable_and_maps tree hsmall
  have hsup : ∀ l ∈ Drisl.links (Dasl.Wire.toOrdered tree), Dasl.Wire.linkSupported l = true :=
    fun l hl => allBdaslLinksSupportedB_sound tree hlinks l
      ((mem_directLinks_iff_mem_drisl_links _).mpr hl)
  exact Dasl.Wire.bdasl_roundtrip tree ⟨hsup, hbound, hord⟩

end Silmaril.Proofs.Formats.Dasl.FunctionBag.Wire
