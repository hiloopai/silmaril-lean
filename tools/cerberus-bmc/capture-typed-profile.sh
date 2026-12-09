#!/usr/bin/env bash
# Opt-in: build the exact pinned checkout with the documented patch(es) first.
set -euo pipefail
branch=false
skeleton=false
provenance=false
guard=false
dependencies=false
memory=false
bounds=false
same_loc=false
pointer_support=false
write_payload=false
exact_rf=false
cat_source=false
coh_coverage=false
hb_rows=false
hb_projection=false
ordinary_verdicts=false
psc_dependencies=false
psc_fence_dependencies=false
common_co=false
primitive_order=false
hb_export=false
release_sequence=false
race_rows=false
common_tid=false
eco_rows=false
cat_probes=false
enumerator=false
enum_probes=false
enum_binary=false
enum_dependencies=false
enum_impl=false
enum_common_rest=false
enum_bind_tail=false
enum_pnvi=false
projected=false
projection_probes=false
ordered=false
return_join=false
admission=false
case ${1:-} in
  --branch) branch=true; shift ;;
  --skeleton) branch=true; skeleton=true; shift ;;
  --provenance) branch=true; skeleton=true; provenance=true; shift ;;
  --guard) branch=true; skeleton=true; provenance=true; guard=true; shift ;;
  --dependencies) branch=true; skeleton=true; provenance=true; guard=true; dependencies=true; shift ;;
  --memory) branch=true; skeleton=true; provenance=true; guard=true; dependencies=true; memory=true; shift ;;
  --bounds) branch=true; skeleton=true; provenance=true; guard=true; dependencies=true; memory=true; bounds=true; shift ;;
  --same-loc) branch=true; skeleton=true; provenance=true; guard=true; dependencies=true; memory=true; bounds=true; same_loc=true; shift ;;
  --pointer-support) branch=true; skeleton=true; provenance=true; guard=true; dependencies=true; memory=true; bounds=true; same_loc=true; pointer_support=true; shift ;;
  --enumerator-pnvi|--enumerator-bind-tail|--enumerator-common-rest|--enumerator-impl|--enumerator-dependencies|--enumerator-binary|--write-payload|--exact-rf|--cat-source|--coh-coverage|--hb-rows|--hb-projection|--eco-rows|--eco-coherence|--ordinary-verdicts|--psc-dependencies|--psc-fence-dependencies|--common-co|--primitive-order|--hb-export|--release-sequence|--race-rows|--common-tid|--cat-source-probes|--enumerator|--enumerator-probes|--projected|--projected-probes|--ordered|--return|--admission)
    [[ $1 == --write-payload ]] || exact_rf=true
    [[ $1 == --write-payload || $1 == --exact-rf ]] || cat_source=true
    [[ $1 != --cat-source-probes ]] || cat_probes=true
    case $1 in --coh-coverage|--hb-rows|--hb-projection) coh_coverage=true ;; esac
    case $1 in --hb-rows|--hb-projection) hb_rows=true ;; esac
    [[ $1 != --hb-projection ]] || hb_projection=true
    case $1 in --enumerator*|--projected*|--return|--admission|--hb-projection) enumerator=true ;; esac
    [[ $1 != --enumerator-probes ]] || enum_probes=true
    case $1 in --enumerator-binary|--enumerator-dependencies|--enumerator-impl|--enumerator-common-rest|--enumerator-bind-tail|--enumerator-pnvi) enum_binary=true ;; esac
    case $1 in --enumerator-dependencies|--enumerator-impl|--enumerator-common-rest|--enumerator-bind-tail|--enumerator-pnvi) enum_dependencies=true ;; esac
    case $1 in --enumerator-impl|--enumerator-common-rest|--enumerator-bind-tail|--enumerator-pnvi) enum_impl=true ;; esac
    case $1 in --enumerator-common-rest|--enumerator-bind-tail|--enumerator-pnvi) enum_common_rest=true ;; esac
    case $1 in --enumerator-bind-tail|--enumerator-pnvi) enum_bind_tail=true ;; esac
    [[ $1 != --enumerator-pnvi ]] || enum_pnvi=true
    case $1 in --projected*|--return|--admission|--hb-projection) projected=true ;; esac
    if [[ $1 == --ordered ]]; then
      ordered=true
      enumerator=true
      projected=true
    fi
    case $1 in --return|--admission|--hb-projection) return_join=true ;; esac
    case $1 in --admission|--hb-projection) admission=true ;; esac
    case $1 in
      --eco-rows|--eco-coherence|--ordinary-verdicts|--psc-dependencies|--psc-fence-dependencies|--common-co|--primitive-order|--hb-export|--release-sequence|--race-rows|--common-tid)
        eco_rows=true; hb_rows=true; coh_coverage=true; enumerator=true
        projected=true; return_join=true; admission=true
        [[ $1 == --eco-rows ]] || hb_projection=true
        [[ $1 != --release-sequence ]] || release_sequence=true
        [[ $1 != --race-rows ]] || race_rows=true
        [[ $1 != --common-tid ]] || common_tid=true
        if [[ $1 == --hb-export ]] || $release_sequence || $race_rows || $common_tid; then hb_export=true; fi
        if [[ $1 == --primitive-order ]] || $hb_export; then primitive_order=true; fi
        if [[ $1 == --common-co ]] || $primitive_order; then common_co=true; fi
        if [[ $1 == --psc-fence-dependencies ]] || $common_co; then psc_fence_dependencies=true; fi
        if [[ $1 == --psc-dependencies ]] || $psc_fence_dependencies; then psc_dependencies=true; fi
        if [[ $1 == --ordinary-verdicts ]] || $psc_dependencies; then ordinary_verdicts=true; fi ;;
    esac
    [[ $1 != --projected-probes ]] || projection_probes=true
    branch=true; skeleton=true; provenance=true; guard=true; dependencies=true; memory=true; bounds=true; same_loc=true; pointer_support=true; write_payload=true; shift ;;
esac
if [[ $# != 2 ]]; then
  echo "usage: $0 [--enumerator-pnvi|--enumerator-bind-tail|--enumerator-common-rest|--enumerator-impl|--enumerator-dependencies|--enumerator-binary|--branch|--skeleton|--provenance|--guard|--dependencies|--memory|--bounds|--same-loc|--pointer-support|--write-payload|--exact-rf|--cat-source|--coh-coverage|--hb-rows|--hb-projection|--eco-rows|--eco-coherence|--ordinary-verdicts|--psc-dependencies|--psc-fence-dependencies|--common-co|--primitive-order|--hb-export|--release-sequence|--race-rows|--common-tid|--cat-source-probes|--enumerator|--enumerator-probes|--projected|--projected-probes|--ordered|--return|--admission] PATCHED_CERBERUS_CHECKOUT NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
checkout=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
ordered_patch="$root/tools/cerberus-bmc/ordered-v1.patch"
pin=b3e11ea334e95359907d4abf9194f0e7fedc6c6a
patch="$root/tools/cerberus-bmc/typed-profile-v1.patch"
fixture="$root/tests/cerberus/fixtures/global-reader.c"
expected="$root/tests/cerberus/fixtures/global-reader-typed-v1.sexp"
install="$checkout/_build/install/default"
test "$(git -C "$checkout" rev-parse HEAD)" = "$pin"
patches=("$patch")
if $branch; then
  extra="$root/tools/cerberus-bmc/typed-branch-v1.patch"
  fixture="$root/tests/cerberus/fixtures/global-reader-branch.c"
  expected="$root/tests/cerberus/fixtures/global-reader-branch-typed-v1.sexp"
  patches+=("$extra")
  # Check sequential patches without modifying files in the built checkout.
  scratch=$(mktemp -d)
  trap 'rm -rf -- "$scratch"' EXIT
  (cd "$checkout"; cp --parents -- backend/bmc/{bmc.ml,typed_profile_export.ml} "$scratch")
  if $pointer_support; then
    pointer_patch="$root/tools/cerberus-bmc/pointer-support-v1.patch"
    (cd "$checkout"; cp --parents -- backend/bmc/{bmc_conc,bmc_incremental}.ml "$scratch")
    if $common_tid; then
      common_tid_patch="$root/tools/cerberus-bmc/common-tid-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$common_tid_patch")
    fi
    if $race_rows; then
      race_rows_patch="$root/tools/cerberus-bmc/race-rows-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$race_rows_patch")
    fi
    if $release_sequence; then
      release_sequence_patch="$root/tools/cerberus-bmc/release-sequence-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$release_sequence_patch")
    fi
    if $hb_export; then
      hb_export_patch="$root/tools/cerberus-bmc/hb-export-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$hb_export_patch")
    fi
    if $primitive_order; then
      primitive_order_patch="$root/tools/cerberus-bmc/primitive-order-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$primitive_order_patch")
    fi
    if $common_co; then
      common_co_patch="$root/tools/cerberus-bmc/common-co-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$common_co_patch")
    fi
    if $psc_fence_dependencies; then
      psc_fence_patch="$root/tools/cerberus-bmc/psc-fence-dependencies-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$psc_fence_patch")
    fi
    if $psc_dependencies; then
      psc_patch="$root/tools/cerberus-bmc/psc-dependencies-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$psc_patch")
    fi
    if $ordinary_verdicts; then
      verdict_patch="$root/tools/cerberus-bmc/ordinary-verdicts-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$verdict_patch")
    fi
    if $eco_rows; then
      eco_patch="$root/tools/cerberus-bmc/eco-rows-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$eco_patch")
    fi
    if $hb_projection; then
      hb_projection_patch="$root/tools/cerberus-bmc/hb-projection-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$hb_projection_patch")
    fi
    if $admission; then
      admission_patch="$root/tools/cerberus-bmc/admission-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$admission_patch")
    fi
    if $return_join; then
      return_patch="$root/tools/cerberus-bmc/return-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$return_patch")
    fi
    if $projected; then
      projected_patch="$root/tools/cerberus-bmc/projected-v1.patch"
      if $ordered; then
        (cd "$scratch"; git apply --no-index --reverse "$ordered_patch")
      fi
      (cd "$scratch"; git apply --no-index --reverse "$projected_patch")
    fi
    if $enum_pnvi; then
      pnvi_patch="$root/tools/cerberus-bmc/pnvi-seven-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$pnvi_patch")
    fi
    if $enumerator; then
      enum_patch="$root/tools/cerberus-bmc/enumerator-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$enum_patch")
    fi
    if $hb_rows; then
      hb_patch="$root/tools/cerberus-bmc/hb-rows-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$hb_patch")
    fi
    if $coh_coverage; then
      coh_patch="$root/tools/cerberus-bmc/coh-coverage-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$coh_patch")
    fi
    if $cat_source; then
      cat_patch="$root/tools/cerberus-bmc/cat-source-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$cat_patch")
    fi
    if $exact_rf; then
      rf_patch="$root/tools/cerberus-bmc/exact-rf-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$rf_patch")
    fi
    if $write_payload; then
      payload_patch="$root/tools/cerberus-bmc/write-payload-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$payload_patch")
    fi
    (cd "$scratch"; git apply --no-index --reverse "$pointer_patch")
  fi
  if $bounds; then
    bounds_patch="$root/tools/cerberus-bmc/target-bounds-v1.patch"
    (cd "$scratch"; git apply --no-index --reverse "$bounds_patch")
  fi
  if $guard; then
    guard_patch="$root/tools/cerberus-bmc/preexec-guard-v1.patch"
    if ! $pointer_support; then
      (cd "$checkout"; cp --parents -- backend/bmc/bmc_incremental.ml "$scratch")
    fi
    if $memory; then
      memory_patch="$root/tools/cerberus-bmc/memory-assertions-v1.patch"
      if ! $pointer_support; then
        (cd "$checkout"; cp --parents -- backend/bmc/bmc_conc.ml "$scratch")
      fi
      if $same_loc; then
        same_loc_patch="$root/tools/cerberus-bmc/same-loc-v1.patch"
        (cd "$scratch"; git apply --no-index --reverse "$same_loc_patch")
      fi
      (cd "$scratch"; git apply --no-index --reverse "$memory_patch")
      git -C "$checkout" show HEAD:backend/bmc/bmc_conc.ml | cmp -- "$scratch/backend/bmc/bmc_conc.ml" -
    fi
    if $dependencies; then
      dependencies_patch="$root/tools/cerberus-bmc/preexec-dependencies-v1.patch"
      (cd "$scratch"; git apply --no-index --reverse "$dependencies_patch")
    fi
    (cd "$scratch"; git apply --no-index --reverse "$guard_patch")
  fi
  (cd "$scratch"; git apply --no-index --reverse "$extra"; git apply --no-index --reverse --check "$patch")
  if $skeleton; then
    (cd "$scratch"; git apply --no-index --reverse "$patch")
    git -C "$checkout" show HEAD:backend/bmc/bmc.ml | cmp -- "$scratch/backend/bmc/bmc.ml" -
    test ! -e "$scratch/backend/bmc/typed_profile_export.ml"
  fi
else
  git -C "$checkout" apply --reverse --check "$patch"
fi
git -C "$checkout" diff --cached --quiet
excluded=(':(exclude)backend/bmc/bmc.ml' ':(exclude)backend/bmc/typed_profile_export.ml')
if $skeleton; then
  skeleton_patch="$root/tools/cerberus-bmc/preexec-skeleton-v1.patch"
  patches+=("$skeleton_patch")
  if $provenance; then
    provenance_patch="$root/tools/cerberus-bmc/preexec-provenance-v1.patch"
    patches+=("$provenance_patch")
    if ! $guard; then
      (cd "$checkout"; cp --parents -- backend/bmc/bmc_incremental.ml "$scratch")
    fi
    (cd "$scratch"; git apply --no-index --reverse "$provenance_patch"; git apply --no-index --reverse "$skeleton_patch")
    git -C "$checkout" show HEAD:backend/bmc/bmc_incremental.ml | cmp -- "$scratch/backend/bmc/bmc_incremental.ml" -
  else
    git -C "$checkout" diff -- backend/bmc/bmc_incremental.ml |
      awk '{print ($0 == " " ? "" : $0)}' | cmp -- "$skeleton_patch" -
  fi
  excluded+=(':(exclude)backend/bmc/bmc_incremental.ml')
fi
if $guard; then patches+=("$guard_patch"); fi
if $dependencies; then patches+=("$dependencies_patch"); fi
if $memory; then
  patches+=("$memory_patch")
  excluded+=(':(exclude)backend/bmc/bmc_conc.ml')
fi
if $bounds; then patches+=("$bounds_patch"); fi
if $same_loc; then patches+=("$same_loc_patch"); fi
if $pointer_support; then patches+=("$pointer_patch"); fi
if $write_payload; then patches+=("$payload_patch"); fi
if $exact_rf; then patches+=("$rf_patch"); fi
if $cat_source; then patches+=("$cat_patch"); fi
if $coh_coverage; then patches+=("$coh_patch"); fi
if $hb_rows; then patches+=("$hb_patch"); fi
if $enumerator; then patches+=("$enum_patch"); fi
if $enum_pnvi; then patches+=("$pnvi_patch"); fi
if $projected; then patches+=("$projected_patch"); fi
if $ordered; then patches+=("$ordered_patch"); fi
if $return_join; then patches+=("$return_patch"); fi
if $admission; then patches+=("$admission_patch"); fi
if $hb_projection; then patches+=("$hb_projection_patch"); fi
if $eco_rows; then patches+=("$eco_patch"); fi
if $ordinary_verdicts; then patches+=("$verdict_patch"); fi
if $psc_dependencies; then
  patches+=("$psc_patch")
  if $psc_fence_dependencies; then patches+=("$psc_fence_patch"); fi
  if $common_co; then patches+=("$common_co_patch"); fi
  if $primitive_order; then patches+=("$primitive_order_patch"); fi
  if $hb_export; then patches+=("$hb_export_patch"); fi
  if $release_sequence; then patches+=("$release_sequence_patch"); fi
  if $race_rows; then patches+=("$race_rows_patch"); fi
  if $common_tid; then patches+=("$common_tid_patch"); fi
  # Same patched executable, but only the bounded PSC term and queue slice.
  ordinary_verdicts=false; eco_rows=false; hb_projection=false; hb_rows=false; coh_coverage=false
  projected=false; return_join=false; admission=false
fi
git -C "$checkout" diff --quiet -- . "${excluded[@]}"
test -x "$install/bin/cerberus-bmc"
mkdir -- "$out"
cp -- "$fixture" "$out/global-reader.c"
ln -s -- "$install" "$out/install"
cd -- "$out"
export CERB_INSTALL_PREFIX=./install
unset SILMARIL_BMC_TYPED_PROFILE SILMARIL_BMC_TYPED_BRANCH SILMARIL_BMC_SKELETON_V1 SILMARIL_BMC_PROVENANCE_V1 SILMARIL_BMC_GUARD_V1 SILMARIL_BMC_DEPENDENCIES_V1 SILMARIL_BMC_MEMORY_V1 SILMARIL_BMC_TARGET_BOUNDS_V1 SILMARIL_BMC_SAME_LOC_V1 SILMARIL_BMC_POINTER_SUPPORT_V1 SILMARIL_BMC_WRITE_PAYLOAD_V1 SILMARIL_BMC_EXACT_RF_V1 SILMARIL_BMC_CAT_SOURCE_V1 SILMARIL_BMC_CAT_SOURCE_PROBE SILMARIL_BMC_ENUMERATOR_V1 SILMARIL_BMC_ENUMERATOR_PROBE SILMARIL_BMC_PROJECTED_V1 SILMARIL_BMC_PROJECTED_PROBE SILMARIL_BMC_ORDERED_V1 SILMARIL_BMC_RETURN_V1 SILMARIL_BMC_ADMISSION_V1
if $admission; then
  export SILMARIL_BMC_ADMISSION_V1=admission.sexp
fi
if $return_join; then
  export SILMARIL_BMC_RETURN_V1=return.sexp
fi
if $projection_probes; then
  export SILMARIL_BMC_PROJECTED_PROBE=1
fi
if $projected; then
  export SILMARIL_BMC_PROJECTED_V1=projected.sexp
fi
if $ordered; then
  export SILMARIL_BMC_ORDERED_V1=ordered.sexp
fi
unset SILMARIL_BMC_ENUMERATOR_BINARY SILMARIL_BMC_ENUMERATOR_DEPENDENCIES SILMARIL_BMC_ENUMERATOR_IMPL SILMARIL_BMC_ENUMERATOR_COMMON_REST SILMARIL_BMC_ENUMERATOR_BIND_TAIL SILMARIL_BMC_ENUMERATOR_PNVI
if $enum_pnvi; then
  export SILMARIL_BMC_ENUMERATOR_PNVI=1
fi
if $enum_bind_tail; then
  export SILMARIL_BMC_ENUMERATOR_BIND_TAIL=1
fi
if $enum_common_rest; then
  export SILMARIL_BMC_ENUMERATOR_COMMON_REST=1
fi
if $enum_impl; then
  export SILMARIL_BMC_ENUMERATOR_IMPL=1
fi
if $enum_binary; then
  export SILMARIL_BMC_ENUMERATOR_BINARY=1
fi
if $enum_dependencies; then
  export SILMARIL_BMC_ENUMERATOR_DEPENDENCIES=1
fi
if $enum_probes; then
  export SILMARIL_BMC_ENUMERATOR_PROBE=enumerator-probes.txt
fi
if $enumerator; then
  export SILMARIL_BMC_ENUMERATOR_V1=enumerator.sexp
fi
if $cat_probes; then
  export SILMARIL_BMC_CAT_SOURCE_PROBE=cat-probes.txt
fi
unset SILMARIL_BMC_COH_ALL_DIAGONALS SILMARIL_BMC_HB_ROWS SILMARIL_BMC_HB_READOUT SILMARIL_BMC_ECO_ROWS
unset SILMARIL_BMC_VERDICT_READOUT SILMARIL_BMC_PSC_DEPENDENCIES SILMARIL_BMC_PSC_FENCE_DEPENDENCIES SILMARIL_BMC_COMMON_CO SILMARIL_BMC_PRIMITIVE_ORDER SILMARIL_BMC_HB_EXPORT SILMARIL_BMC_RELEASE_SEQUENCE SILMARIL_BMC_RACE_ROWS SILMARIL_BMC_TID_ROWS
if $common_tid; then export SILMARIL_BMC_TID_ROWS=1
elif $race_rows; then export SILMARIL_BMC_RACE_ROWS=1 SILMARIL_BMC_HB_ROWS=1 SILMARIL_BMC_COH_ALL_DIAGONALS=1
elif $release_sequence; then export SILMARIL_BMC_RELEASE_SEQUENCE=1
elif $hb_export; then export SILMARIL_BMC_HB_EXPORT=1 SILMARIL_BMC_HB_ROWS=1 SILMARIL_BMC_COH_ALL_DIAGONALS=1
elif $primitive_order; then export SILMARIL_BMC_PRIMITIVE_ORDER=1
elif $common_co; then export SILMARIL_BMC_COMMON_CO=1
elif $psc_fence_dependencies; then export SILMARIL_BMC_PSC_FENCE_DEPENDENCIES=1
elif $psc_dependencies; then export SILMARIL_BMC_PSC_DEPENDENCIES=1; fi
if $ordinary_verdicts; then export SILMARIL_BMC_VERDICT_READOUT=verdict-readouts.txt; fi
if $cat_source; then
  export SILMARIL_BMC_CAT_SOURCE_V1=cat-source.sexp
fi
if $coh_coverage; then
  export SILMARIL_BMC_COH_ALL_DIAGONALS=1
fi
if $hb_rows; then
  export SILMARIL_BMC_HB_ROWS=1
fi
if $hb_projection; then
  export SILMARIL_BMC_HB_READOUT=hb-readouts.txt
fi
if $eco_rows; then
  export SILMARIL_BMC_ECO_ROWS=1
fi
if $exact_rf; then
  export SILMARIL_BMC_EXACT_RF_V1=rf.sexp
fi
if $write_payload; then
  export SILMARIL_BMC_WRITE_PAYLOAD_V1=payload.sexp
fi
if $pointer_support; then
  export SILMARIL_BMC_POINTER_SUPPORT_V1=pointer.sexp
fi
if $same_loc; then
  export SILMARIL_BMC_SAME_LOC_V1=same-loc.sexp
fi
if $bounds; then
  export SILMARIL_BMC_TARGET_BOUNDS_V1=bounds.sexp
fi
if $memory; then
  export SILMARIL_BMC_MEMORY_V1=memory.sexp
fi
if $dependencies; then
  export SILMARIL_BMC_DEPENDENCIES_V1=dependencies.sexp
fi
if $guard; then
  export SILMARIL_BMC_GUARD_V1=guard.sexp
fi
if $provenance; then
  export SILMARIL_BMC_PROVENANCE_V1=provenance.sexp
fi
if $skeleton; then
  export SILMARIL_BMC_SKELETON_V1=skeleton.sexp
fi
if $branch; then
  export SILMARIL_BMC_TYPED_BRANCH=typed.sexp
else
  export SILMARIL_BMC_TYPED_PROFILE=typed.sexp
fi
cmd=(./install/bin/cerberus-bmc --nolibc --bmc=true --bmc-mode=c --bmc_seq=false
  --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 --bmc_all_execs=true
  --bmc_output_model=true --bmc_debug=6 --bmc-cat="$checkout/runtime/bmc/rc11.cat"
  global-reader.c)
printf '%q ' "${cmd[@]}" > command
printf '\n' >> command
sha256sum "${patches[@]}" global-reader.c "$checkout/runtime/bmc/rc11.cat" "${cmd[0]}" > inputs.sha256
timeout 45s "${cmd[@]}" > stdout 2> stderr
sha256sum typed.sexp graph_0.dot > outputs.sha256
cmp -- typed.sexp "$expected"
if $skeleton; then
  sha256sum skeleton.sexp >> outputs.sha256
  cmp -- skeleton.sexp "$root/tests/cerberus/fixtures/global-reader-branch-skeleton-v1.sexp"
  printf 'Pre-SMT skeleton capture matches the checked fixture: %s\n' "$out/skeleton.sexp"
fi
if $provenance; then
  sha256sum provenance.sexp >> outputs.sha256
  cmp -- provenance.sexp "$root/tests/cerberus/fixtures/global-reader-branch-provenance-v1.sexp"
  printf 'Pre-SMT provenance matches the checked fixture: %s\n' "$out/provenance.sexp"
fi
if $guard; then
  sha256sum guard.sexp >> outputs.sha256
  cmp -- guard.sexp "$root/tests/cerberus/fixtures/global-reader-branch-guard-v1.sexp"
  printf 'Pre-SMT guard capture matches the checked fixture: %s\n' "$out/guard.sexp"
fi
if $dependencies; then
  sha256sum dependencies.sexp >> outputs.sha256
  cmp -- dependencies.sexp "$root/tests/cerberus/fixtures/global-reader-branch-dependencies-v1.sexp"
  printf 'Pre-SMT dependency capture matches the checked fixture: %s\n' "$out/dependencies.sexp"
fi
if $memory; then
  sha256sum memory.sexp >> outputs.sha256
  cmp -- memory.sexp "$root/tests/cerberus/fixtures/global-reader-branch-memory-v1.sexp"
  printf 'Pre-SMT memory assertion capture matches the checked fixture: %s\n' "$out/memory.sexp"
fi
if $bounds; then
  sha256sum bounds.sexp >> outputs.sha256
  cmp -- bounds.sexp "$root/tests/cerberus/fixtures/global-reader-branch-bounds-v1.sexp"
  printf 'Installed target bound capture matches the checked fixture: %s\n' "$out/bounds.sexp"
fi
if $same_loc; then
  sha256sum same-loc.sexp >> outputs.sha256
  cmp -- same-loc.sexp "$root/tests/cerberus/fixtures/global-reader-branch-same-loc-v1.sexp"
  printf 'Pre-SMT same_loc capture matches the checked fixture: %s\n' "$out/same-loc.sexp"
fi
if $pointer_support; then
  sha256sum pointer.sexp >> outputs.sha256
  cmp -- pointer.sexp "$root/tests/cerberus/fixtures/global-reader-branch-pointer-v1.sexp"
  printf 'Pointer support capture matches the checked fixture: %s\n' "$out/pointer.sexp"
fi
if $write_payload; then
  sha256sum payload.sexp >> outputs.sha256
  cmp -- payload.sexp "$root/tests/cerberus/fixtures/global-reader-branch-write-payload-v1.sexp"
  printf 'Write-payload capture matches the checked fixture: %s\n' "$out/payload.sexp"
fi
if $exact_rf; then
  sha256sum rf.sexp >> outputs.sha256
  cmp -- rf.sexp "$root/tests/cerberus/fixtures/global-reader-branch-exact-rf-v1.sexp"
  printf 'Exact RF capture matches the checked fixture: %s\n' "$out/rf.sexp"
fi
if $cat_source; then
  sha256sum cat-source.sexp >> outputs.sha256
  cat_fixture=global-reader-branch-cat-source-v1.sexp
  if $coh_coverage; then cat_fixture=global-reader-branch-coh-coverage-v1.sexp; fi
  if $hb_rows; then cat_fixture=global-reader-branch-hb-rows-v1.sexp; fi
  if $eco_rows; then cat_fixture=global-reader-branch-eco-rows-v1.sexp; fi
  if $ordinary_verdicts; then cat_fixture=global-reader-branch-verdict-cat-source-v1.sexp; fi
  if $common_tid; then cat_fixture=global-reader-branch-common-tid-cat-source-v1.sexp
  elif $race_rows; then cat_fixture=global-reader-branch-race-rows-cat-source-v1.sexp
  elif $release_sequence; then cat_fixture=global-reader-branch-release-sequence-cat-source-v1.sexp
  elif $hb_export; then cat_fixture=global-reader-branch-hb-export-cat-source-v1.sexp
  elif $primitive_order; then cat_fixture=global-reader-branch-primitive-order-cat-source-v1.sexp
  elif $common_co; then cat_fixture=global-reader-branch-common-co-cat-source-v1.sexp
  elif $psc_fence_dependencies; then cat_fixture=global-reader-branch-psc-fence-dependencies-cat-source-v1.sexp
  elif $psc_dependencies; then cat_fixture=global-reader-branch-psc-dependencies-cat-source-v1.sexp; fi
  cmp -- cat-source.sexp "$root/tests/cerberus/fixtures/$cat_fixture"
  printf 'CAT source capture matches the checked fixture: %s\n' "$out/cat-source.sexp"
fi
if $cat_probes; then
  diff -u - cat-probes.txt <<'EXPECTED'
initial-guard unsat-status sat-revalidated
initial-guard-no-po unsat-status sat-revalidated
future-guard unsat-status sat-revalidated
stale-result unsat-status sat-revalidated
stale-result-no-apart unsat-status sat-revalidated
initial-result unsat-status sat-revalidated
EXPECTED
  printf 'CAT source mutation controls passed: %s\n' "$out/cat-probes.txt"
fi
model_fixture_prefix=global-reader-branch-
if $hb_projection; then
  model_fixture_prefix=global-reader-branch-hb-projection-
  sha256sum hb-readouts.txt >> outputs.sha256
  hb_fixture=global-reader-branch-hb-projection-v1.txt
  if $eco_rows; then hb_fixture=global-reader-branch-eco-hb-v1.txt; fi
  if $ordinary_verdicts; then hb_fixture=global-reader-branch-verdict-hb-v1.txt; fi
  cmp -- hb-readouts.txt "$root/tests/cerberus/fixtures/$hb_fixture"
fi
if $eco_rows; then model_fixture_prefix=global-reader-branch-eco-; fi
if $common_tid; then model_fixture_prefix=global-reader-branch-common-tid-
elif $race_rows; then model_fixture_prefix=global-reader-branch-race-rows-
elif $release_sequence; then model_fixture_prefix=global-reader-branch-release-sequence-
elif $hb_export; then model_fixture_prefix=global-reader-branch-hb-export-
elif $primitive_order; then model_fixture_prefix=global-reader-branch-primitive-order-
elif $common_co; then model_fixture_prefix=global-reader-branch-common-co-
elif $psc_fence_dependencies; then model_fixture_prefix=global-reader-branch-psc-fence-dependencies-
elif $psc_dependencies; then model_fixture_prefix=global-reader-branch-psc-dependencies-; fi
if $ordinary_verdicts; then
  model_fixture_prefix=global-reader-branch-verdict-
  sha256sum verdict-readouts.txt >> outputs.sha256
  cmp -- verdict-readouts.txt "$root/tests/cerberus/fixtures/global-reader-branch-verdict-readouts-v1.txt"
fi
if $enumerator; then
  sha256sum enumerator.sexp >> outputs.sha256
  enum_fixture_prefix=$model_fixture_prefix
  if $enum_pnvi; then enum_fixture_prefix=global-reader-branch-pnvi-seven-
  elif $enum_bind_tail; then enum_fixture_prefix=global-reader-branch-bind-tail-
  elif $enum_common_rest; then enum_fixture_prefix=global-reader-branch-common-rest-
  elif $enum_impl; then enum_fixture_prefix=global-reader-branch-target-impl-
  elif $enum_dependencies; then enum_fixture_prefix=global-reader-branch-dependency-grid-
  elif $enum_binary; then enum_fixture_prefix=global-reader-branch-binary-; fi
  cmp -- enumerator.sexp "$root/tests/cerberus/fixtures/${enum_fixture_prefix}enumerator-v1.sexp"
  printf 'Same-model enumerator receipt matches the checked fixture: %s\n' "$out/enumerator.sexp"
fi
if $enum_probes; then
  diff -u - enumerator-probes.txt <<'EXPECTED'
wrong-slot rejected
checkpoint-model rejected
substituted-return rejected
false-tracked-payload rejected
stale-blocker rejected
EXPECTED
  printf 'Enumerator provenance and validation probes passed: %s\n' "$out/enumerator-probes.txt"
fi
if $projected; then
  sha256sum projected.sexp >> outputs.sha256
  projected_fixture="$root/tests/cerberus/fixtures/${model_fixture_prefix}projected-v1.sexp"
  if $ordered; then
    if ! cmp -- projected.sexp "$projected_fixture"; then
      checker="$out/check-ordered-semantic.lean"
      cat > "$checker" <<'CHECKER'
module
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Ordered.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Defs
open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton
#eval show IO Unit from do
  let some actualPath ← IO.getEnv "ORDERED_ACTUAL" | throw (IO.userError "actual path")
  let some expectedPath ← IO.getEnv "ORDERED_EXPECTED" | throw (IO.userError "expected path")
  let some orderedPath ← IO.getEnv "ORDERED_ORDERED" | throw (IO.userError "ordered path")
  let some actual := Projected.decode (← IO.FS.readFile actualPath) | throw (IO.userError "actual projected wire")
  let some expected := Projected.decode (← IO.FS.readFile expectedPath) | throw (IO.userError "expected projected wire")
  let some ordered := Ordered.decode (← IO.FS.readFile orderedPath) | throw (IO.userError "ordered wire")
  unless Ordered.coCapturedJoin ordered actual do
    throw (IO.userError "co-captured ordered/projected join")
  unless Ordered.projectedEqExceptObservedAddresses actual expected do
    throw (IO.userError "ordered-only projected comparison rejected")
  let some e := actual.executions.head? | throw (IO.userError "actual execution")
  let changedResult := {e with retValue := e.retValue + 1}
  unless !Ordered.executionEqExceptAddress changedResult e do
    throw (IO.userError "changed semantic field accepted")
  let brokenAddress := {e with ast := {e.ast with terms := e.ast.terms.set! 166 (.int 99)}}
  unless !Ordered.projectedEqExceptObservedAddresses {actual with executions := [brokenAddress]} expected do
    throw (IO.userError "broken address relationship accepted")
  let movedAddress := {e with ast := {e.ast with terms := e.ast.terms.set! 163 (.app 67 [164])}}
  unless !Ordered.projectedEqExceptObservedAddresses {actual with executions := [movedAddress]} expected do
    throw (IO.userError "moved address position accepted")
  let shifted := {e with ast := {e.ast with
    terms := (e.ast.terms.set! 163 (.int 7)).set! 166 (.int 10)}}
  unless Ordered.projectedEqExceptObservedAddresses {actual with executions := [shifted]} expected do
    throw (IO.userError "joint address shift rejected")
  let unrelated := {e with ast := {e.ast with terms := e.ast.terms.set! 32 (.int 1)}}
  unless !Ordered.projectedEqExceptObservedAddresses {actual with executions := [unrelated]} expected do
    throw (IO.userError "unrelated integer accepted")
CHECKER
      (cd "$root" && ORDERED_ACTUAL="$out/projected.sexp" ORDERED_EXPECTED="$projected_fixture" \
        ORDERED_ORDERED="$out/ordered.sexp" lake env lean "$checker")
    fi
  else
    cmp -- projected.sexp "$projected_fixture"
  fi
  printf 'Same-model projected execution matches the checked fixture: %s\n' "$out/projected.sexp"
fi
if $ordered; then
  ordered_fixture="$root/tests/cerberus/fixtures/${model_fixture_prefix}ordered-v1.sexp"
  test -s ordered.sexp
  sha256sum ordered.sexp >> outputs.sha256
  cmp -- ordered.sexp "$ordered_fixture"
  printf 'Raw same-model extraction order matches the checked fixture: %s\n' "$out/ordered.sexp"
fi
if $return_join; then
  sha256sum return.sexp >> outputs.sha256
  cmp -- return.sexp "$root/tests/cerberus/fixtures/${model_fixture_prefix}return-v1.sexp"
  printf 'Same-model return slice matches the checked fixture: %s\n' "$out/return.sexp"
fi
if $admission; then
  sha256sum admission.sexp >> outputs.sha256
  cmp -- admission.sexp "$root/tests/cerberus/fixtures/${model_fixture_prefix}admission-v1.sexp"
  printf 'Same-model shared valuation readouts match the checked fixture: %s\n' "$out/admission.sexp"
fi
if $projection_probes; then
  printf 'Projected relation and block literal mutation probes passed.\n'
fi
printf 'Typed profile capture matches the checked fixture: %s\n' "$out/typed.sexp"
