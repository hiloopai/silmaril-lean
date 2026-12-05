# Structural PML4 parent lowering

This checked helper pins the complete certified ACL2 8.7
IA32E-LA-TO-PA-PML4-TABLE/11 body through the existing PML4 fixture.
It introduces no operation binding and no frontier root.

The reusable Term and Frame structures retain a Raw term, its typed
lower result and the exact ordered lambda actuals. Frame.close
constructs the original lambda and proves its evaluator equation by
the kernel definition. Term.branch does the same for IF branches.
The generated source records eleven source lambda frames, from the outer
call through normalized linear and base addresses, entry-address call,
RM-LOW-64 entry read, the three permission arguments, the marking-view
split, the MV handoff and the fault continuation. Each frame's actual list
and formals come from the pinned parent. The remaining PDPT and return
branches stay as the exact pinned Raw remainder.

This is the largest source-connected slice completed independently
without specializing the address operation. The first missing bridge
is a theorem instantiating the fault frame's remainder with the
already checked field and permission projections. It requires
carrying the dependent Fin environments across the permission and
fault frames. The entry-address result, permission and PDPT remain
explicit.
The separate #7379 address branch is not modified or duplicated.

Run the warning-strict checks.

    lake build --wfail +Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Tests
    python3 -I tools/acl2-x86isa/check_pml4_parent.py
    python3 -I tools/acl2-x86isa/check_pml4_parent_outer.py

Pdpt.lean continues after the fault binder. It locates that binder's
scope and IF by descending the lambda bodies of the generated
remainder, so it restates none of the preceding frames. Term.branch
splits on FAULT-FLG and keeps the fault arm as the exact pinned Raw
subterm. The nil-fault arm closes two frames, the shifted PDPT base
and the MV binding of the explicit PDPT call, around the post-PDPT
MV binder and return. That body is the body of the #7398
Pml4Returns.Source.finish source, checked by rfl, and its evaluation
is the #7398 finish projection of the PDPT call. The permission, PDPT
and address calls stay explicit Pml4Walk.Calls parameters.

FaultArm.lean covers the other FAULT-FLG arm. The #7398
Pml4Returns.Source.fault is a binder of VAL and X86 to MV-NTH 1 and 2
of MV around exactly the parent's fault arm, checked by rfl. A frame
for that binder and a scope-transport equation move the arm between
the two scopes. When VAL and X86 are MV-NTH 1 and 2 of a result, the
arm evaluates to the #7398 faultReturn projection of that result.

check_pml4_parent_outer.py generates OuterSource.lean, which keeps
the APP-VIEW split that the frame generator skips: its
(NOT (APP-VIEW X86)) test and its (T 0 X86) return arm. It checks
that the pinned parent body is the outer frame around that IF, whose
walking arm is the generated frames around the generated remainder.
Outer.lean lowers the complete body, proves its raw equality with
OuterSource.body by rfl, and evaluates the outer frame and IF as the
#7398 Pml4Walk.prelude given the walking arm's evaluation as a
hypothesis.

FaultEnv.lean closes the MV and fault-binder frames over that
continuation. fault_enter lists the binder's eighteen output slots:
MV-NTH 0, 1 and 2 of MV, then fifteen carried bindings. mv_enter binds
MV to the explicit PAGING-ENTRY-NO-PAGE-FAULT-P call. With a NIL
MV-NTH 0 of that call, the MV lambda evaluates to the #7398 finish
projection of the explicit PDPT call. The fault arm stays Raw.

MvEnv.lean closes the permission-argument and marking frames over the
MV lambda, and the linear, base, entry-address and entry frames over
those. mv_env lists the MV frame's sixteen input slots: MARKING-VIEW
of X86, the U/S, R/W and XD entry fields and twelve carried bindings.
With a NIL permission flag, the frames after the RM-LOW-64 read
evaluate to the #7398 Pml4Walk.continuation, and the frames from the
linear-address normalization evaluate to Pml4Walk.walk on the
APP-VIEW branch they occupy. The outer frame, the APP-VIEW IF and its
other branch, and the fault arm are not composed.

BodyEval.lean composes these. Through the fault frame the fault arm's
hypotheses hold by rfl, so both permission arms of the frames after
the entry read are the #7398 continuation, and the pinned walking arm
is #7398's walk on its APP-VIEW branch. With Outer.split_eval, the
complete pinned parent body evaluates to Pml4Walk.walk for every
supplied Pml4Walk.Calls. The calls are not instantiated, and no
external binding is closed.

The only axioms in the structural tests are propext, Classical.choice
and Quot.sound. Six external step bindings remain open.
