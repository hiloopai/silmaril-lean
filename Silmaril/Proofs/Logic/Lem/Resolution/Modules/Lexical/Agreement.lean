module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs
public import Silmaril.Logic.Lem.Resolution.Modules.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Lexical.Proofs

variable {path : Key} {ds : List Surface.Decl} {a b : Namespace} {C D : Policy}

private theorem imports_step (h : ImportsAgree path ds a b) (m : Namespace) :
    ImportsAgree path ds (a.overlay m) (b.overlay m) := by
  intro _ _ site p hp
  change (m.modules ++ a.modules).lookup _ = (m.modules ++ b.modules).lookup _
  rw [List.lookup_append, List.lookup_append, h site p hp]

private theorem imports_group (h : ImportsAgree path ds a b) (ms : List Namespace) (act : Surface.ModuleAction) :
    ImportsAgree path ds (if act matches .importOnly then a else ms.foldl Namespace.overlay a)
      (if act matches .importOnly then b else ms.foldl Namespace.overlay b) := by
  split
  · exact h
  · intro _ _ site p hp
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Namespace.overlay_modules, Namespace.overlay_modules, h site p hp]

private theorem transfer {p m} (found : a.ContainsModule (components p) m)
    (eq : a.modules.lookup p.root.val = b.modules.lookup p.root.val) :
    b.ContainsModule (components p) m := by
  cases found with
  | child h rest => exact .child (eq.symm.trans h) rest

private theorem transfer_group {ps ms} (h : ModuleGroup a ps ms)
    (eq : ∀ p ∈ ps, a.modules.lookup p.root.val = b.modules.lookup p.root.val) : ModuleGroup b ps ms := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (transfer hm (eq _ (.head _))) (ih (fun p hp => eq p (.tail _ hp)))

private theorem imports_tail {d} (h : ImportsAgree path (d :: ds) a b) : ImportsAgree path ds a b :=
  fun site => h (.tail site)

private theorem agree_tail {d} (h : Agree path (d :: ds) C D) : Agree path ds C D :=
  fun site => h (.tail site)

theorem transport {es rs} (h : Block C path a ds es rs) (vis : ImportsAgree path ds a b) :
    Block C path b ds es rs := by
  induction h generalizing b with
  | done => exact .done
  | binding allow c _ ih => exact .binding allow c (ih (imports_step (imports_tail vis) _))
  | claim _ ih => exact .claim (ih (imports_tail vis))
  | modules g _ ih =>
    exact .modules (transfer_group g (vis .head)) (ih (imports_group (imports_tail vis) _ _))
  | «alias» m _ ih =>
    exact .alias (transfer m (vis .head _ (.head _))) (ih (imports_step (imports_tail vis) _))
  | nest _ _ inner ih =>
    exact .nest (inner fun site => vis (.nest site)) (ih (imports_step (imports_tail vis) _))

theorem agree {es rs fs ss} (h : Block C path a ds es rs)
    (g : Block D path a ds fs ss) (same : Agree path ds C D) : es = fs ∧ rs = ss := by
  induction h generalizing fs ss with
  | done => cases g; exact ⟨rfl, rfl⟩
  | @binding _ _ d _ _ _ _ allow c _ ih =>
    cases d
    cases g with
    | binding _ d tail =>
      cases same .head allow c d
      obtain ⟨rfl, rfl⟩ := ih tail (agree_tail same)
      exact ⟨rfl, rfl⟩
    | claim | modules | «alias» | nest => cases allow
  | claim _ ih =>
    cases g with
    | binding allow => cases allow
    | claim tail => exact ih tail (agree_tail same)
  | modules m _ ih =>
    cases g with
    | binding allow => cases allow
    | modules n tail =>
      cases m.unique n
      obtain ⟨rfl, rfl⟩ := ih tail (agree_tail same)
      exact ⟨rfl, rfl⟩
  | «alias» m _ ih =>
    cases g with
    | binding allow => cases allow
    | «alias» n tail =>
      cases m.unique n
      obtain ⟨rfl, rfl⟩ := ih tail (agree_tail same)
      exact ⟨rfl, rfl⟩
  | nest _ _ inner ih =>
    cases g with
    | binding allow => cases allow
    | nest n tail =>
      obtain ⟨rfl, _⟩ := inner n (fun site => same (.nest site))
      obtain ⟨rfl, rfl⟩ := ih tail (agree_tail same)
      exact ⟨rfl, rfl⟩

theorem ordinary : Agree path ds Ordinary Ordinary := by
  intro k d vs ws _ _ h g
  cases h with
  | spec => cases g; rfl
  | value h =>
    cases g with
    | value g =>
      cases Option.some.inj (h.symm.trans g)
      rfl

theorem to_ordinary {es rs} (h : Block C path a ds es rs) (source : OrdinaryAt path ds C) :
    Block Ordinary path a ds es rs := by
  induction h with
  | done => exact .done
  | @binding _ _ d _ _ _ _ allow c _ ih =>
    cases d
    exact .binding allow (source .head allow c) (ih fun site => source (.tail site))
  | claim _ ih => exact .claim (ih fun site => source (.tail site))
  | modules g _ ih => exact .modules g (ih fun site => source (.tail site))
  | «alias» m _ ih => exact .alias m (ih fun site => source (.tail site))
  | nest _ _ inner ih =>
    exact .nest (inner fun site => source (.nest site)) (ih fun site => source (.tail site))

private theorem private_tail {x d} (h : Private C path (d :: ds) x) : Private C path ds x :=
  fun y hy => h y (.tail _ hy)

theorem privacy {es rs x} (h : Block C path a ds es rs) (silent : Private C path ds x) (init : Namespace) :
    (es.foldl Namespace.overlay init).values.lookup x = init.values.lookup x := by
  induction h generalizing init with
  | done => rfl
  | @binding _ _ _ _ vs _ _ _ c _ ih =>
    rw [List.foldl_cons, ih (private_tail silent)]
    change (vs ++ init.values).lookup x = _
    rw [List.lookup_append, (silent _ (.head _)).2 _ c]
    rfl
  | claim _ ih => exact ih (private_tail silent) init
  | @modules _ _ _ a _ _ _ _ _ _ _ ih =>
    have off := (silent _ (.head _)).1
    cases a <;> first | exact ih (private_tail silent) init | cases off
  | «alias» _ _ ih | nest _ _ _ ih => exact ih (private_tail silent) _

end Silmaril.Logic.Lem.Elaboration.Lexical.Proofs
