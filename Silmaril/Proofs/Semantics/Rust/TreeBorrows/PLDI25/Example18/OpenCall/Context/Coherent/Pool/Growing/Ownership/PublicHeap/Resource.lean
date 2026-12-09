module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
variable {tags publicCalls : GName} {view view' : HeapletView} {owners owners' : CallMap}
variable {t s t' s' : Sparse.State}
local bi (IProp GF)

private theorem erase_at {loc : Location} :
    PublicScalar.At (GF := GF) tags publicCalls t s loc ⊢
      ⌜PublicAt PublicScalar.Observation t.heap s.heap loc⌝ := by
  unfold PublicAt
  iintro #atByte
  iapply pure_forall.2
  iintro %value
  iapply pure_wand.1
  iintro %found
  ihave ⟨%other, %facts, _⟩ := PublicScalar.read_at found $$ atByte
  exact pure_intro ⟨other, facts⟩

private theorem frame_at {loc : Location}
    (target : t'.heap loc = t.heap loc) (source : s'.heap loc = s.heap loc) :
    PublicScalar.At (GF := GF) tags publicCalls t s loc ⊢
      PublicScalar.At tags publicCalls t' s' loc := by
  simp only [PublicScalar.At, target, source]
  exact .rfl

/-- Both empty physical entry heaps satisfy the clause without resources. -/
theorem empty :
    ⊢ Related (GF := GF) tags publicCalls view owners Sparse.empty Sparse.empty := by
  iunfold Related
  isplit
  · exact pure_intro (fun _ => rfl)
  imodintro
  iintro %loc %present
  cases present

/-- When every present target byte is actually private, no scalar fragments
are required. This is useful before publishing a fully represented writer. -/
theorem of_private (domain : ∀ loc, (s.heap loc).isSome = (t.heap loc).isSome)
    (privateAt : ∀ loc, (t.heap loc).isSome = true → view.privateAt owners loc) :
    ⊢ Related (GF := GF) tags publicCalls view owners t s := by
  iunfold Related
  isplit
  · exact pure_intro domain
  imodintro
  iintro %loc %present
  iright
  exact pure_intro (privateAt loc present)

/-- Erase only the heap resources. The existing directional proof supplies
the independent block, freshness, call and ownership clauses. -/
theorem project {scalar : Sparse.Scalar → Sparse.Scalar → Prop}
    (state : StateRel scalar view owners t s) :
    Related (GF := GF) tags publicCalls view owners t s ⊢
      ⌜StateRel PublicScalar.Observation view owners t s⌝ := by
  iunfold Related
  iintro ⟨%domain, #locations⟩
  have erase :
      iprop(∀ loc : Location, ⌜(t.heap loc).isSome = true⌝ -∗
        PublicScalar.At (GF := GF) tags publicCalls t s loc ∨ ⌜view.privateAt owners loc⌝) ⊢
      ⌜∀ loc, (t.heap loc).isSome = true →
        PublicAt PublicScalar.Observation t.heap s.heap loc ∨ view.privateAt owners loc⌝ := by
    iintro #locations
    iapply pure_forall.2
    iintro %loc
    iapply pure_wand.1
    iintro %present
    ihave (atByte | %privateAt) := locations $$ %loc %present
    · ihave %lookup := erase_at $$ atByte
      exact pure_intro (.inl lookup)
    · exact pure_intro (.inr privateAt)
  ihave %heap := erase $$ locations
  exact pure_intro ⟨domain, state.blocks, state.nextTag, state.nextCall, state.calls, heap,
    state.live, state.uniqueOwner⟩

/-- A present byte outside the private interpretation has the public
assertion at its actual physical location. -/
theorem at_public {loc : Location} (present : (t.heap loc).isSome = true)
    (noPrivate : ¬ view.privateAt owners loc) :
    Related (GF := GF) tags publicCalls view owners t s ⊢
      PublicScalar.At tags publicCalls t s loc := by
  iunfold Related
  iintro ⟨_, #locations⟩
  ihave (atByte | %privateAt) := locations $$ %loc %present
  · iexact atByte
  · exact (noPrivate privateAt).elim

/-- Preserve all locations outside an explicit effect footprint. The
footprint includes both modified bytes and locations that can lose their
private witness. The caller restores the actual resource at each covered byte. -/
theorem update (footprint : Location → Prop)
    (domain : ∀ loc, (s'.heap loc).isSome = (t'.heap loc).isSome)
    (targetFrame : ∀ loc, ¬ footprint loc → t'.heap loc = t.heap loc)
    (sourceFrame : ∀ loc, ¬ footprint loc → s'.heap loc = s.heap loc)
    (privateFrame : ∀ loc, ¬ footprint loc → view.privateAt owners loc → view'.privateAt owners' loc) :
    ⊢ Related (GF := GF) tags publicCalls view owners t s -∗
      (□ ∀ loc : Location, ⌜footprint loc ∧ (t'.heap loc).isSome = true⌝ -∗
        PublicScalar.At tags publicCalls t' s' loc ∨ ⌜view'.privateAt owners' loc⌝) -∗
      Related tags publicCalls view' owners' t' s' := by
  iunfold Related
  iintro ⟨_, #locations⟩ #patch
  isplit
  · exact pure_intro domain
  imodintro
  iintro %loc %present
  by_cases affected : footprint loc
  · iapply patch $$ %loc %(And.intro affected present)
  · have target := targetFrame loc affected
    have oldPresent : (t.heap loc).isSome = true := by rwa [target] at present
    ihave (atByte | %privateAt) := locations $$ %loc %oldPresent
    · ileft
      iapply (frame_at target (sourceFrame loc affected)) $$ atByte
    · iright
      exact pure_intro (privateFrame loc affected privateAt)

/-- Publish a byte without changing either physical heap. Other locations
retain their public assertion or their private witness. -/
theorem publish {loc : Location} (privateFrame : ∀ other, other ≠ loc →
    view.privateAt owners other → view'.privateAt owners' other) :
    ⊢ Related (GF := GF) tags publicCalls view owners t s -∗
      PublicScalar.At tags publicCalls t s loc -∗ Related tags publicCalls view' owners' t s := by
  iintro #heap #published
  ihave %domain := (show Related (GF := GF) tags publicCalls view owners t s ⊢
      ⌜∀ loc, (s.heap loc).isSome = (t.heap loc).isSome⌝ from sep_elim_left) $$ heap
  have carry := update (GF := GF) (tags := tags) (publicCalls := publicCalls) (t := t) (s := s) (t' := t) (s' := s) (fun other => other = loc)
    domain (fun _ _ => rfl) (fun _ _ => rfl) privateFrame
  iapply carry $$ heap
  imodintro
  iintro %other %covered
  have same := covered.1
  subst other
  ileft
  iexact published

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap
