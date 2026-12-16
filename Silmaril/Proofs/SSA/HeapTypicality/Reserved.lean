module

public import Silmaril.SSA.HeapTypicality.Reserved.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! Validity of the physical representation of logical cells. -/

public section

namespace SSA.HeapTypicality.Reserved.Proofs

open Nom Ref SepAlg SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N]

theorem encode_support (v : Val N) : supp (𝔸 := N) (encode v) = supp v := by
  cases v <;> simp [encode, Val.supp_num]

private theorem decode_support (v : Val N) : supp (𝔸 := N) (decode v) = supp v := by
  cases v <;> simp [decode, Val.supp_num]

theorem stepRead (l : N) (w : Heap N) : (implementation N).machine.step ⟨.read, l⟩ w =
    (w.val l).map fun v => {Res.mk ∅ (decode v, w)} := rfl

theorem spec_valid (f : SEOp) : ((Reserved.specs N).sp f).Valid ((Reserved.specs N).fresh f) := by
  cases f with
  | ch => exact Std.specs_valid .ch
  | free =>
    rintro l b _ ⟨u, rfl⟩ g w hj
    exact Std.specs_valid .free l b _ ⟨encode u, rfl⟩ g w hj
  | alloc =>
    intro (v : Val N) b h hh g w hj
    have hs := Std.specs_valid .alloc (encode v) b h hh g w hj
    rw [encode_support] at hs
    exact hs
  | write =>
    rintro ⟨l, v⟩ b _ ⟨u, rfl⟩ g w hj
    have hs := Std.specs_valid .write (l, encode v) b _ ⟨encode u, rfl⟩ g w hj
    have hv : supp (𝔸 := N) (l, encode v) = supp (l, v) := by rw [supp_prod, supp_prod, encode_support]
    rw [hv] at hs
    exact hs
  | read =>
    rintro (l : N) (v : Val N) _ rfl g w hj
    have hh := (of_join_single (join_comm hj)).1
    refine ⟨{Res.mk ∅ (v, w)}, ?_, Set.singleton_ne_empty _, fun _ ho => ?_⟩
    · change (implementation N).machine.step ⟨.read, l⟩ w = _
      rw [stepRead, hh, Option.map_some, decode_encode]
      rfl
    · refine ⟨∅, v, cell l v, w, ho, Finset.disjoint_empty_left _, hj, ⟨rfl, rfl⟩, ?_, nofun⟩
      rw [supp_prod]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_left)

theorem equivariant : (implementation N).machine.Equivariant := by
  rintro π ⟨f, a⟩ w
  cases f with
  | ch => exact Std.equivariant π ⟨.ch, a⟩ w
  | free => exact Std.equivariant π ⟨.free, a⟩ w
  | alloc =>
    change Val N at a
    change (mach N).step ⟨.alloc, encode (π • a)⟩ (π • w) = _
    rw [encode_smul]
    exact Std.equivariant π ⟨.alloc, encode a⟩ w
  | write =>
    obtain ⟨l, v⟩ : N × Val N := a
    change (mach N).step ⟨.write, (π l, encode (π • v))⟩ (π • w) = _
    rw [encode_smul]
    exact Std.equivariant π ⟨.write, (l, encode v)⟩ w
  | read =>
    change N at a
    change (implementation N).machine.step ⟨.read, π a⟩ (π • w) = _
    rw [stepRead, stepRead, Heap.smul_val, FinPerm.inv_apply_self]
    cases w.val a with
    | none => rfl
    | some v =>
      change some ({Res.mk ∅ (decode (π • v), π • w)} : Set (Res N (Val N × Heap N))) =
        some ((fun x : Res N (Val N × Heap N) => π • x) '' {Res.mk ∅ (decode v, w)})
      rw [Set.image_singleton]
      cases v <;> rfl

theorem write_support (l : N) (v : Val N) :
    supp (𝔸 := N) (⟨SEOp.write, (l, encode v)⟩ : (asig N).Act) =
      supp (𝔸 := N) (⟨SEOp.write, (l, v)⟩ : (asig N).Act) := by
  rw [ActSig.supp_act, ActSig.supp_act]
  change supp (𝔸 := N) (l, encode v) = supp (l, v)
  rw [supp_prod, supp_prod, encode_support]

theorem noInvent : (implementation N).machine.NoInvent := by
  rintro ⟨f, a⟩ w O h o ho
  cases f with
  | ch => exact Std.noInvent ⟨.ch, a⟩ w O h o ho
  | free => exact Std.noInvent ⟨.free, a⟩ w O h o ho
  | alloc =>
    change Val N at a
    have e := Std.noInvent ⟨.alloc, encode a⟩ w O h o ho
    rw [Std.supp_alloc, encode_support] at e
    rw [Std.supp_alloc]
    exact e
  | write =>
    obtain ⟨l, v⟩ : N × Val N := a
    have e := Std.noInvent ⟨.write, (l, encode v)⟩ w O h o ho
    rwa [write_support] at e
  | read =>
    change N at a
    rw [stepRead] at h
    cases e : w.val a with
    | none => rw [e] at h; cases h
    | some v =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      obtain rfl := Set.mem_singleton_iff.mp ho
      change supp (𝔸 := N) (Res.mk (𝔸 := N) ∅ (decode v, w)) ⊆ _ ∪ supp w
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, decode_support]
      exact (Finset.union_subset (Heap.supp_val_subset e) le_rfl).trans Finset.subset_union_right

end SSA.HeapTypicality.Reserved.Proofs
