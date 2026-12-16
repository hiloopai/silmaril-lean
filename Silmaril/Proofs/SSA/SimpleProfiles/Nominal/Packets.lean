module

public import Silmaril.SSA.SimpleProfiles.Nominal.Packets

/-! # Use snapshot validity to discharge profile object checks -/

public section
namespace Silmaril.Proofs.SSA.SimpleProfiles.Nominal

open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SimpleProfiles.Nominal
open Silmaril.SSA.SQLite.CallsABI.Nominal
  (PtrSpec PtrContext DataPtr pointer_roundtrip pointer_spec reconstruct_spec)

theorem packetOrigin_checked (s : Schema) (ctx : PtrContext Nat) (expected : PtrSpec)
    (p : DataPtr Nat "void") (o : Origin) (ok : packetOrigin? s ctx expected p = some o) :
    p.metadata = expected ∧ p.origin = some o.loc ∧ o.tag = expected.tag ∧
      o.space = expected.space ∧ o.capacity = expected.extent.size ∧
      ctx.fits expected p.bits o.loc o.block := by
  unfold packetOrigin? at ok
  obtain ⟨q, checked, rest⟩ := Option.bind_eq_some_iff.mp ok
  have same := (reconstruct_spec ..).mp checked
  subst p
  obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨block, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj rest
  obtain ⟨_, descriptor, null | ⟨y, b, hy, fits⟩⟩ := (pointer_spec ..).mp q.property
  · simp [hx] at null
  · have xy := Option.some.inj (hx.symm.trans hy)
    subst y
    have bb := Option.some.inj (hb.symm.trans fits.1.1)
    subst b
    exact ⟨descriptor, hx, rfl, rfl, rfl, fits⟩

theorem lengthPacket_live (ctx : PtrContext Nat) (p : DataPtr Nat lengthSpec.tag)
    (ok : p.valid length.locals ctx lengthSpec) (nonnull : p.bits ≠ 0#64) :
    nChar.live (lengthObjects ctx p.voidPtr) p.bits := by
  obtain ⟨wf, _, null | ⟨x, b, px, fits⟩⟩ := (pointer_spec ..).mp ok
  · exact (nonnull null.2.1).elim
  have projected : packetOrigin? length ctx lengthSpec p.voidPtr =
      some ⟨lengthSpec.tag, lengthSpec.space, x, b, lengthSpec.extent.size⟩ := by
    simp [packetOrigin?, pointer_roundtrip _ _ _ _ ok, px, fits.1.1]
  let os := lengthObjects ctx p.voidPtr
  let o : Origin := ⟨lengthSpec.tag, lengthSpec.space, x, b, lengthSpec.extent.size⟩
  have key : os.origin nChar.ptr.tag p.bits = some o := by
    change (do
      guard (lengthSpec.tag == lengthSpec.tag && p.bits == p.bits)
      packetOrigin? length ctx lengthSpec p.voidPtr) = some o
    simp [projected, o]
    rfl
  have valid : o.valid os nChar.ptr nChar.extent p.bits :=
    ⟨rfl, rfl, nonnull, ⟨wf.2.2.1, Nat.le_refl _⟩, fits.2.1.symm, fits.1⟩
  change nChar.live os p.bits = true
  simp [Cell.live, Objects.recover?, key, valid]
  decide +kernel

end Silmaril.Proofs.SSA.SimpleProfiles.Nominal
