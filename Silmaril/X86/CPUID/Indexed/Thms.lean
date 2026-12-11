module

public import Silmaril.X86.CPUID.Indexed.Defs
public import Silmaril.X86.CPUID.Thms

/-! Indexed observations commute with register transport and oracle specifications. -/

public section
namespace Silmaril.X86.CPUID

open Machine.ArchFragment (TotalRepr TotalParse)
open Pages
variable (c : CPUIDImplementation) (p : Specs.QueryPolicy) (q : CPUIDQuery)

namespace CPUIDImplementation

@[simp] theorem ofPages_page : ofPages c.page = c := rfl
@[simp] theorem page_ofPages (f : (q : CPUIDQuery) → Data q) : (ofPages f).page = f := rfl

theorem page_observe (t : Specs.TypedQuery) :
    Specs.TypedResult.pageEquiv t (Specs.observe c t) = c.page t.raw := rfl

theorem policyPage?_observe? (t : Specs.TypedQuery) :
    (p.observe? c t).map (Specs.TypedResult.pageEquiv t) = c.policyPage? p t.raw := by
  unfold policyPage? Specs.QueryPolicy.observe? Specs.QueryPolicy.read?
  split <;> rfl

theorem policyPage?_some (x : Data q) :
    c.policyPage? p q = some x ↔ p.supports c.result q ∧ c.page q = x := by
  simp [policyPage?, Specs.QueryPolicy.read?, page]

theorem policyPage?_none :
    c.policyPage? p q = none ↔ p.supports c.result q = false := by
  simp [policyPage?, Specs.QueryPolicy.read?]

theorem page?_checkedObserve? (t : Specs.TypedQuery) :
    (p.checkedObserve? c t).map (Specs.TypedResult.pageEquiv t) = c.page? p t.raw := by
  unfold page? Specs.QueryPolicy.checkedObserve?
  cases p.checkedRead? c.result t.raw <;> rfl

theorem page?_some (x : Data q) :
    c.page? p q = some x ↔ p.enumerated c.result q ∧ c.page q = x := by
  simp [page?, Specs.QueryPolicy.checkedRead?, page]

theorem page?_none :
    c.page? p q = none ↔ p.enumerated c.result q = false := by
  simp [page?, Specs.QueryPolicy.checkedRead?]

theorem page?_eq_policyPage? (h : Specs.EnumerationConsistent p c.result) :
    c.page? p q = c.policyPage? p q :=
  congrArg (Option.map (Pages.decode q)) h.read_eq

theorem page?_observe? (t : Specs.TypedQuery) (h : Specs.EnumerationConsistent p c.result) :
    (p.observe? c t).map (Specs.TypedResult.pageEquiv t) = c.page? p t.raw := by
  rw [page?_eq_policyPage? _ _ _ h, policyPage?_observe?]

theorem page?_supported (k : Specs.Coordinate) :
    (c.page? p k.query).isSome = k.supported p c.result := by
  unfold page? Specs.QueryPolicy.checkedRead? Specs.Coordinate.supported
  split <;> simp_all

end CPUIDImplementation

theorem payload_projection (r : Registers Sets.output) :
    TotalParse.parse (Machine.ArchFragment.Registers.restrict Sets.vendor_output r) =
      (TotalParse.parse r : Leaf0Page).vendor :=
  congrArg Payload12.unpack (vendor_projection r)

/-- A codec parses the complete selection by decoding the observed words. -/
theorem post_decode {α : Type} [WordCodec α] (s : State) :
    (TotalParse.parse (Registers.selected Sets.output_core (post c s)) : α) =
      WordCodec.decode (c.result (inputQuery s)) :=
  congrArg WordCodec.decode (post_output c s)

/-- Fix the index from the prestate. The result registers no longer contain the inputs. -/
theorem post_page (s : State) :
    TotalParse.parse (Registers.selected Sets.output_core (post c s)) = c.page (inputQuery s) :=
  post_decode c s

theorem post_page_repr (s : State) :
    TotalRepr.repr (c.page (inputQuery s)) = Registers.selected Sets.output_core (post c s) :=
  post_representation c s

theorem post_policyPage?_some (s : State) :
    c.policyPage? p (inputQuery s) =
      some (TotalParse.parse (Registers.selected Sets.output_core (post c s))) ↔
      p.supports c.result (inputQuery s) := by
  rw [post_page, CPUIDImplementation.policyPage?_some, and_iff_left rfl]

theorem post_page?_some (s : State) :
    c.page? p (inputQuery s) =
      some (TotalParse.parse (Registers.selected Sets.output_core (post c s))) ↔
      p.enumerated c.result (inputQuery s) := by
  rw [post_page, CPUIDImplementation.page?_some, and_iff_left rfl]

theorem post_leaf0 (s : State) {n : UInt32} (h : inputQuery s = ⟨0, n⟩) :
    TotalParse.parse (Registers.selected Sets.output_core (post c s)) =
      Data.leaf0 (c.page ⟨0, n⟩) :=
  congrArg Leaf0Page.ofWords ((post_output c s).trans (congrArg c.result h))

theorem post_leaf1 (s : State) {n : UInt32} (h : inputQuery s = ⟨1, n⟩) :
    TotalParse.parse (Registers.selected Sets.output_core (post c s)) =
      Data.leaf1 (c.page ⟨1, n⟩) :=
  congrArg Leaf1Page.ofWords ((post_output c s).trans (congrArg c.result h))

theorem post_payload (s : State) (h : (inputQuery s).leaf = 0) :
    TotalParse.parse (Registers.selected Sets.vendor_core (post c s)) =
      (Data.leaf0 (c.page ⟨0, (inputQuery s).subleaf⟩)).vendor :=
  congrArg Payload12.unpack (post_vendor c s h)

theorem project_page (B : Specs.BundleSpec) (x : Data q) :
    Specs.project B q (Pages.encode x) ↔ ∃ d : CPUIDImplementation, B.models d ∧ d.page q = x :=
  ⟨fun ⟨d, hd, hw⟩ => ⟨⟨d⟩, hd, congrArg (Pages.decode q) hw⟩,
   fun ⟨d, hd, hx⟩ => ⟨d.result, hd, congrArg Pages.encode hx⟩⟩

theorem lift_page (R : Specs.ResultSpec) :
    (Specs.lift R).models c ↔ ∀ t, R t (Pages.encode (c.page t)) := Iff.rfl

theorem post_page_project {B : Specs.BundleSpec} (h : B.models c) (s : State) :
    Specs.project B (inputQuery s) (Pages.encode
      (TotalParse.parse (Registers.selected Sets.output_core (post c s)) : Data (inputQuery s))) :=
  post_project h s

/-- Both support and the bit value come from the same implementation. -/
theorem possibleBit_page (B : Specs.BundleSpec) (k : Specs.Coordinate) (i : Fin 32) (v : Bool) :
    Specs.possibleBit B p k i v ↔ ∃ d : CPUIDImplementation,
      B.models d ∧ k.supported p d.result ∧ (d.page k.query).bit k.output i = v := by
  simp only [Data.bit_eq]
  exact ⟨fun ⟨d, h⟩ => ⟨⟨d⟩, h⟩, fun ⟨d, h⟩ => ⟨d.result, h⟩⟩

/-- Reading the bit of a checked page is equivalent to supporting the coordinate
and observing that value on the raw page. A hidden reply has neither value. -/
theorem checked_bit (k : Specs.Coordinate) (i : Fin 32) (v : Bool) :
    (c.page? p k.query).map (fun x => x.bit k.output i) = some v ↔
      k.supported p c.result ∧ (c.page k.query).bit k.output i = v := by
  simp [CPUIDImplementation.page?, Specs.QueryPolicy.checkedRead?, Specs.Coordinate.supported,
    CPUIDImplementation.page]

theorem possibleBit_checked (B : Specs.BundleSpec) (k : Specs.Coordinate) (i : Fin 32) (v : Bool) :
    Specs.possibleBit B p k i v ↔ ∃ d : CPUIDImplementation, B.models d ∧
      (d.page? p k.query).map (fun x => x.bit k.output i) = some v := by
  simp only [checked_bit, possibleBit_page]

/-- The discovery guard uses the same masks as the indexed XSAVE pages. -/
theorem xstateComponent_pages (i : UInt32) :
    Specs.xstateComponent (c.result ⟨0xd, 0⟩) (c.result ⟨0xd, 1⟩) i =
      ((Data.xcr0 (c.page ⟨0xd, 0⟩)).toNat.testBit i.toNat ||
       (Data.xss (c.page ⟨0xd, 1⟩)).toNat.testBit i.toNat) := rfl

theorem present_page (f : Specs.FeatureNeed) :
    f.present p c.result ↔ f.coord.supported p c.result ∧
      (c.page f.coord.query).bit f.coord.output f.location.2 := by
  rw [Data.bit_eq, Specs.FeatureNeed.present, Bool.and_eq_true]
  rfl

theorem avx2_present (profile : Profile) :
    Specs.FeatureNeed.avx2.present p c.result ↔ Specs.FeatureWord.leaf7Ebx.coord.supported p c.result ∧
      (c.page ⟨7, 0⟩).flag? profile "avx2" = some true := by
  have h : (c.page ⟨7, 0⟩).flag? profile "avx2" = some ((c.page ⟨7, 0⟩).bit .ebx 5) := Data.avx2_eq _ profile
  rw [h, Option.some.injEq]
  exact present_page c p .avx2

/-- Under the Intel interpretation, active TSX clearing suppresses both named flags. -/
theorem tsx_page {st : Specs.MSRState} (h : Specs.tsxEffect st p c.result)
    (ha : Specs.tsxCpuidClear st) (hs : Specs.FeatureWord.leaf7Ebx.coord.supported p c.result) :
    (c.page ⟨7, 0⟩).flag? .intel "hle" = some false ∧
      (c.page ⟨7, 0⟩).flag? .intel "rtm" = some false := by
  obtain ⟨hle, rtm⟩ := Specs.tsxEffect_bits h ha hs
  exact ⟨congrArg some ((Data.bit_eq (c.page ⟨7, 0⟩) .ebx 4).trans hle),
    congrArg some ((Data.bit_eq (c.page ⟨7, 0⟩) .ebx 11).trans rtm)⟩

end Silmaril.X86.CPUID
