module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Operators

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration

theorem publish_lookup {α β : Type} [BEq α] [LawfulBEq α] {x : α} {y : β}
    {f : α → Option β} (found : f x = some y) {ks : List α} (mem : x ∈ ks) :
    (publishKeys ks f).lookup x = some y := by
  induction ks with
  | nil => simp at mem
  | cons k ks ih =>
    by_cases e : x = k
    · subst k; simp [publishKeys, found]
    · have rest := ih ((List.mem_cons.mp mem).resolve_left e)
      unfold publishKeys at *
      cases h : f k <;> simp [h, List.lookup_cons, show (x == k) = false by simp [e], rest]

theorem binding {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}
    (a : Assigned P s ds) (d : Surface.TypeDef) (mem : d ∈ ds) :
    let out := s.install a.pub (.types ds)
    ∃ e, P.ledger.visible.lookup (s.key d.name.val) = some e ∧
      a.batch.scope.visible.lookup (s.key d.name.val) = some e ∧
      out.visible.typeBindingAt [d.name.val] = some e ∧ out.exports.typeBindingAt [d.name.val] = some e := by
  have agree : BindingsMatch P.ledger a.batch.scope s.path ds := by
    cases a with
    | regular a => exact a.bindings
    | indexed a => exact a.bindings
    | nested a => exact a.bindings
  obtain ⟨present, same⟩ := agree d mem
  obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp present
  have bound := same.trans found
  have keys : a.pub.typeBindings = publishKeys (ds.map (·.name.val))
      (fun x => a.batch.scope.visible.lookup (s.path ++ [x])) := by
    cases a <;> rfl
  have pub : a.pub.typeBindings.lookup d.name.val = some e := by
    rw [keys]; exact publish_lookup (f := fun x => a.batch.scope.visible.lookup (s.path ++ [x])) bound
      (List.mem_map.mpr ⟨d, mem, rfl⟩)
  have ready : a.pub.pending = none := by cases a <;> rfl
  refine ⟨e, found, bound, ?_, ?_⟩ <;>
    simp [Scope.install, ready, Scope.publish, Namespace.typeBindingAt, Namespace.overlay,
      Namespace.symbols, List.lookup_append, pub]

theorem exposes (w : World) {H : Header} {G : Group H} (ks : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (h : G.Realizes w.types)
    (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x) (ok : Presents ks G i c) (fs : List Key) :
    Exposes (w.install (primitives ks G w fresh h fs)).frame h i c x := by
  simp only [Presents, name] at ok
  refine ⟨.inr (H.modulePath ++ [x], .op anchor i c .ctor), ?_, ?_⟩
  · simp [World.frame, World.install, World.batch, primitives, names, ok.1, ok.2, Entry.map, Hom.right]
  · exact fun δ xs => h.ctor_eq anchor i c δ xs

theorem exposesFamily (w : World) {H : Header} {G : Group H} (ks fs : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (free : ∀ k ∈ fs, (w.familyAt k).isNone)
    (h : G.Realizes w.types) (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x) (ok : Presents fs G i c) :
    ExposesFamily (w.install (primitives ks G w fresh h fs)).frame h i c x := by
  simp only [Presents, name] at ok
  let k := H.modulePath ++ [x]
  let p := primitives ks G w fresh h fs
  have found : p.families.lookup k = some ((G.ctorFamily i c).map (keyed G k)) := by
    apply publish_lookup _ ok.1
    simp [k, ok.2]; rfl
  let _ := w.types
  let incl : @Pattern.Includes w.types _ _ (w.install p).runtime h.model :=
    ⟨(keyed G k).comp Hom.right, rfl⟩
  exact ⟨incl, World.install_family p (Option.isNone_iff_eq_none.mp (free k ok.1)) found⟩

theorem exports (w : World) {H : Header} {G : Group H} (ks fs : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (free : ∀ k ∈ fs, (w.familyAt k).isNone)
    (h : G.Realizes w.types) (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x)
    (ok : Presents (if H.lengths = 0 then ks else fs) G i c) :
    Exports (w.install (primitives ks G w fresh h fs)).frame h i c x := by
  unfold Exports
  by_cases sized : H.lengths = 0
  · rw [ite_eq_left sized] at ok ⊢
    exact exposes w ks fresh h i c x name ok fs
  · rw [ite_eq_right sized] at ok ⊢
    exact exposesFamily w ks fs fresh free h i c x name ok

theorem mixedExports (w : World) {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
    {L : Indexed.Labels G heads} (ks fs : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (free : ∀ k ∈ fs, (w.familyAt k).isNone)
    (h : L.Realizes w.types) (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x)
    (ok : Presents (if (heads i).numArity = 0 then ks else fs) G i c) :
    Mixed.Exports (w.install (Mixed.primitives L ks fs w fresh h)).frame h i c x := by
  let k := H.modulePath ++ [x]
  let p := Mixed.primitives L ks fs w fresh h
  let _ := w.types
  let f : Pattern.Includes (w.install p).runtime h.model := ⟨(Mixed.keyed L k).comp Hom.right, rfl⟩
  refine ⟨f, ?_⟩
  simp only [Presents, name] at ok
  split <;> rename_i e
  · rw [ite_eq_left e] at ok
    simp only [World.frame, World.install, World.batch, Mixed.primitives, Mixed.names, ok.1, ok.2, ↓reduceIte]
    rfl
  · rw [ite_eq_right e] at ok
    have found : p.families.lookup k = some ((L.ctorFamily i c).map (Mixed.keyed L k)) := by
      apply publish_lookup _ ok.1
      simp [k, ok.2]; rfl
    exact World.install_family p (Option.isNone_iff_eq_none.mp (free k ok.1)) found

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
