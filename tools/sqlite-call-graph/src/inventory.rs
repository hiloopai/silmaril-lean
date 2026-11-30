use crate::elf::{
    decode, near_target, rip_memory_address, DynamicSymbol, Image, Region, SymbolGap,
};
use crate::graph::{Graph, Kind, Mode, Site};
use crate::{hex, va, Result, DIGEST};
use iced_x86::{FlowControl, Instruction, Mnemonic};
use object::{elf, Object, ObjectSection, SectionFlags};
use serde::Serialize;
use std::collections::BTreeMap;
use std::ops::Range;

const MODEL: &str = "x86-64-linux-sysv-elf-decoded-candidates/v1";
const SCOPE: &str = "sqlite-3.54.1-gcc-o2-symbol-and-linker-regions/v1";

#[derive(Serialize)]
struct RegionEvidence {
    node: String,
    section: String,
    start: String,
    end: String,
    decoded_end: String,
    instructions: usize,
}

#[derive(Serialize)]
struct Transfer {
    caller: String,
    site: String,
    bytes: String,
    class: &'static str,
    direct_target: Option<String>,
    rip_memory_address: Option<String>,
    disposition: &'static str,
}

#[derive(Serialize)]
struct RelocationEvidence<'a> {
    address: String,
    elf_type: u32,
    addend: i64,
    section: Option<&'a str>,
    symbol: Option<&'a DynamicSymbol>,
    code_pointer_target: Option<String>,
    function_pointer_candidate: Option<String>,
}

#[derive(Serialize)]
pub struct Evidence<'a> {
    artifact_sha256: &'static str,
    model_id: &'static str,
    scope_id: &'static str,
    defined_function_records: usize,
    skipped_symbols: &'a [SymbolGap],
    file_backed_executable_segments: Vec<[String; 2]>,
    uncovered_executable_ranges: Vec<[String; 2]>,
    regions: Vec<RegionEvidence>,
    transfers: Vec<Transfer>,
    dynamic_relocations: Vec<RelocationEvidence<'a>>,
}

fn range_hex(range: &Range<u64>) -> [String; 2] {
    [va(range.start), va(range.end)]
}

fn uncovered(executable: &[Range<u64>], decoded: &[Range<u64>]) -> Vec<[String; 2]> {
    let mut gaps = Vec::new();
    for load in executable {
        let mut cursor = load.start;
        for region in decoded {
            let start = region.start.max(load.start);
            let end = region.end.min(load.end);
            if start >= end {
                continue;
            }
            if cursor < start {
                gaps.push(range_hex(&(cursor..start)));
            }
            cursor = cursor.max(end);
        }
        if cursor < load.end {
            gaps.push(range_hex(&(cursor..load.end)));
        }
    }
    gaps
}

fn relocation_evidence<'a>(image: &'a Image<'a>) -> Result<Vec<RelocationEvidence<'a>>> {
    let sections = image
        .file
        .sections()
        .filter(|s| matches!(s.flags(), SectionFlags::Elf { sh_flags } if sh_flags & u64::from(elf::SHF_ALLOC) != 0))
        .map(|s| Ok((s.address()..s.address() + s.size(), s.name()?)))
        .collect::<Result<Vec<_>>>()?;
    let mut rows = Vec::new();
    for reloc in &image.relocations {
        let section = sections
            .iter()
            .find(|(range, _)| range.contains(&reloc.address))
            .map(|(_, name)| *name);
        // An address stored by a relocation is evidence of a code pointer.
        // It gives no provenance for any particular indirect transfer.
        let pointer = match (reloc.kind, &reloc.symbol) {
            (elf::R_X86_64_RELATIVE, None) => u64::try_from(reloc.addend).ok(),
            (elf::R_X86_64_64, Some(symbol)) if !symbol.undefined => {
                symbol.value.checked_add_signed(reloc.addend)
            }
            _ => None,
        };
        let code_pointer_target =
            pointer.filter(|target| image.exec_ranges.iter().any(|range| range.contains(target)));
        let function_pointer_candidate = code_pointer_target.and_then(|target| {
            let region = image.region_at(target)?;
            (region.address == target && !region.is_plt).then(|| region.id())
        });
        rows.push(RelocationEvidence {
            address: va(reloc.address),
            elf_type: reloc.kind,
            addend: reloc.addend,
            section,
            symbol: reloc.symbol.as_ref(),
            code_pointer_target: code_pointer_target.map(va),
            function_pointer_candidate,
        });
    }
    Ok(rows)
}

fn transfer_class(instr: &Instruction) -> Option<(&'static str, Kind)> {
    Some(match instr.flow_control() {
        FlowControl::Call if instr.mnemonic() == Mnemonic::Call => ("direct-call", Kind::Call),
        FlowControl::IndirectCall => ("indirect-call", Kind::Call),
        FlowControl::UnconditionalBranch => ("direct-jump", Kind::Tail),
        FlowControl::ConditionalBranch => ("conditional-jump", Kind::Unknown),
        FlowControl::IndirectBranch => ("indirect-jump", Kind::Unknown),
        FlowControl::Call
        | FlowControl::Interrupt
        | FlowControl::Exception
        | FlowControl::XbeginXabortXend => ("other-transfer", Kind::Unknown),
        FlowControl::Next | FlowControl::Return => return None,
    })
}

fn candidates(
    image: &Image<'_>,
    region: &Region<'_>,
    instructions: &[Instruction],
    nodes: &mut BTreeMap<String, String>,
    sites: &mut Vec<Site>,
    transfers: &mut Vec<Transfer>,
) {
    let caller = region.id();
    for instr in instructions {
        let Some((class, mut kind)) = transfer_class(instr) else {
            continue;
        };
        let direct = near_target(instr);
        let slot = rip_memory_address(instr);
        let mut targets = Vec::new();
        let mut in_graph = true;
        let disposition = if let Some(target) = direct {
            let local = (region.address..region.end()).contains(&target);
            if local && matches!(class, "direct-jump" | "conditional-jump") {
                if instructions
                    .binary_search_by_key(&target, Instruction::ip)
                    .is_ok()
                {
                    in_graph = false;
                    "local-branch"
                } else {
                    kind = Kind::Unknown;
                    "local-target-without-decoded-boundary"
                }
            } else if let Some(destination) = image.region_at(target) {
                if target == destination.address {
                    targets.push(destination.id());
                    if destination.is_plt {
                        "plt-entry"
                    } else {
                        "region-entry"
                    }
                } else {
                    "interior-target"
                }
            } else {
                "target-outside-regions"
            }
        } else if let Some(symbol) = slot.and_then(|address| image.got.get(&address)) {
            let id = format!("import:{symbol}");
            nodes.insert(id.clone(), symbol.clone());
            targets.push(id);
            kind = Kind::Import;
            "dynamic-symbol-hint"
        } else {
            "unresolved"
        };

        let offset = (instr.ip() - region.address) as usize;
        let site = va(instr.ip());
        transfers.push(Transfer {
            caller: caller.clone(),
            site: site.clone(),
            bytes: hex(&region.bytes[offset..offset + instr.len()]),
            class,
            direct_target: direct.map(va),
            rip_memory_address: slot.map(va),
            disposition,
        });
        if in_graph {
            sites.push(Site(caller.clone(), site, kind, Mode::Open, targets));
        }
    }
}

pub fn extract<'a>(image: &'a Image<'a>) -> Result<(Graph, Evidence<'a>)> {
    let mut nodes = BTreeMap::new();
    let mut sites = Vec::new();
    let mut transfers = Vec::new();
    let mut coverage = Vec::new();
    let mut regions = Vec::new();
    for region in &image.regions {
        nodes.insert(region.id(), region.label());
        let instructions: Vec<_> = decode(region.bytes, region.address)
            .into_iter()
            .take_while(|instr| !instr.is_invalid())
            .collect();
        let end = instructions
            .last()
            .map_or(region.address, Instruction::next_ip);
        coverage.push(region.address..end);
        regions.push(RegionEvidence {
            node: region.id(),
            section: region.section.clone(),
            start: va(region.address),
            end: va(region.end()),
            decoded_end: va(end),
            instructions: instructions.len(),
        });
        candidates(
            image,
            region,
            &instructions,
            &mut nodes,
            &mut sites,
            &mut transfers,
        );
    }
    let evidence = Evidence {
        artifact_sha256: DIGEST,
        model_id: MODEL,
        scope_id: SCOPE,
        defined_function_records: image.function_records,
        skipped_symbols: &image.symbol_gaps,
        file_backed_executable_segments: image.exec_ranges.iter().map(range_hex).collect(),
        uncovered_executable_ranges: uncovered(&image.exec_ranges, &coverage),
        regions,
        transfers,
        dynamic_relocations: relocation_evidence(image)?,
    };
    let graph = Graph::new(MODEL, SCOPE, nodes, sites);
    graph.validate()?;
    Ok((graph, evidence))
}
