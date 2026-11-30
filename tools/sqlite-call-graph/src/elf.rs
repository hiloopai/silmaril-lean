// ELF identity, symbol spans and version names adapted from the ELF comparison
// in PR #5406 (a29561a4a16ee37a98e569412a4b8ede52e47793).
use crate::{va, Result};
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind};
use object::read::elf::Sym;
use object::{
    elf, Architecture, BinaryFormat, Object, ObjectKind, ObjectSection, ObjectSegment,
    ObjectSymbol, ObjectSymbolTable, RelocationFlags, RelocationTarget, SectionFlags, SegmentFlags,
    SymbolFlags,
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

pub type Elf<'a> = object::File<'a>;

pub fn decode(bytes: &[u8], address: u64) -> Decoder<'_> {
    Decoder::with_ip(64, bytes, address, DecoderOptions::NONE)
}

// Same direct-target test as the comparison analyzer.
pub fn near_target(instr: &Instruction) -> Option<u64> {
    matches!(
        instr.op0_kind(),
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
    )
    .then(|| instr.near_branch_target())
}

pub fn rip_memory_address(instr: &Instruction) -> Option<u64> {
    instr
        .is_ip_rel_memory_operand()
        .then(|| instr.ip_rel_memory_address())
}

pub struct Region<'a> {
    pub address: u64,
    pub bytes: &'a [u8],
    pub section: String,
    pub names: BTreeSet<String>,
    pub is_plt: bool,
}

impl Region<'_> {
    pub fn end(&self) -> u64 {
        self.address + self.bytes.len() as u64
    }

    pub fn id(&self) -> String {
        let prefix = if self.is_plt { "plt" } else { "va" };
        format!("{prefix}:{}", va(self.address))
    }

    pub fn label(&self) -> String {
        self.names.iter().cloned().collect::<Vec<_>>().join(" | ")
    }
}

#[derive(Serialize)]
pub struct SymbolGap {
    address: String,
    size: u64,
    names: BTreeSet<String>,
    reason: &'static str,
}

impl SymbolGap {
    fn new(address: u64, size: u64, names: BTreeSet<String>, reason: &'static str) -> Self {
        Self {
            address: va(address),
            size,
            names,
            reason,
        }
    }
}

#[derive(Serialize)]
pub struct DynamicSymbol {
    pub name: String,
    pub undefined: bool,
    #[serde(serialize_with = "serialize_va")]
    pub value: u64,
}

fn serialize_va<S: serde::Serializer>(
    address: &u64,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    serializer.serialize_str(&va(*address))
}

pub struct Reloc {
    pub address: u64,
    pub kind: u32,
    pub addend: i64,
    pub symbol: Option<DynamicSymbol>,
}

pub struct Image<'a> {
    pub file: Elf<'a>,
    pub regions: Vec<Region<'a>>,
    pub exec_ranges: Vec<Range<u64>>,
    pub symbol_gaps: Vec<SymbolGap>,
    pub function_records: usize,
    pub relocations: Vec<Reloc>,
    pub got: BTreeMap<u64, String>,
}

impl<'a> Image<'a> {
    pub fn read(data: &'a [u8]) -> Result<Self> {
        let file = object::File::parse(data)?;
        if file.format() != BinaryFormat::Elf
            || file.architecture() != Architecture::X86_64
            || file.kind() != ObjectKind::Dynamic
            || !file.is_little_endian()
            || !file.is_64()
        {
            return Err("expected x86-64 little-endian ELF64 shared object".into());
        }
        let mut exec_ranges = Vec::new();
        for segment in file.segments().filter(executable_segment) {
            let address = segment.address();
            exec_ranges.push(address..address + segment.file_range().1);
        }
        exec_ranges.sort_by_key(|range| range.start);
        let (function_records, mut regions, symbol_gaps) = functions(&file)?;
        let (relocations, got) = relocations(&file)?;
        regions.extend(linker_regions(&file, &got)?);
        regions.sort_by_key(|region| region.address);
        if regions
            .windows(2)
            .any(|pair| pair[0].end() > pair[1].address)
        {
            return Err("linker region overlaps another scan region".into());
        }
        Ok(Self {
            file,
            regions,
            exec_ranges,
            symbol_gaps,
            function_records,
            relocations,
            got,
        })
    }

    pub fn region_at(&self, address: u64) -> Option<&Region<'a>> {
        let index = self
            .regions
            .partition_point(|region| region.address <= address)
            .checked_sub(1)?;
        let region = &self.regions[index];
        (address < region.end()).then_some(region)
    }
}

fn executable_segment<'a>(segment: &impl ObjectSegment<'a>) -> bool {
    matches!(segment.flags(), SegmentFlags::Elf { p_flags } if p_flags & elf::PF_X != 0)
}

fn executable_section<'a>(section: &impl ObjectSection<'a>) -> bool {
    matches!(section.flags(), SectionFlags::Elf { sh_flags }
        if sh_flags & (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64
            == (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64)
}

fn executable_bytes<'a>(
    file: &Elf<'a>,
    section: &impl ObjectSection<'a>,
    address: u64,
    size: u64,
) -> Option<&'a [u8]> {
    if !executable_section(section) {
        return None;
    }
    let file_offset = section
        .file_range()?
        .0
        .checked_add(address.checked_sub(section.address())?)?;
    let bytes = section.data_range(address, size).ok().flatten()?;
    file.segments()
        .filter(executable_segment)
        .any(|segment| {
            let (offset, length) = segment.file_range();
            address.checked_sub(segment.address()).is_some_and(|delta| {
                delta.checked_add(size).is_some_and(|end| end <= length)
                    && offset.checked_add(delta) == Some(file_offset)
            })
        })
        .then_some(bytes)
}

fn functions<'a>(file: &Elf<'a>) -> Result<(usize, Vec<Region<'a>>, Vec<SymbolGap>)> {
    let mut records = 0;
    let mut gaps = Vec::new();
    let mut ranges = BTreeMap::new();
    for sym in file.symbols() {
        let SymbolFlags::Elf { st_info, .. } = sym.flags() else {
            unreachable!("validated ELF");
        };
        if !matches!(st_info & 0xf, elf::STT_FUNC | elf::STT_GNU_IFUNC) || sym.is_undefined() {
            continue;
        }
        records += 1;
        let (address, size) = (sym.address(), sym.size());
        let name = sym.name().unwrap_or("");
        let extent = sym.section_index().and_then(|index| {
            let section = file.section_by_index(index).ok()?;
            Some((
                executable_bytes(file, &section, address, size)?,
                section.name().ok()?,
            ))
        });
        match extent {
            Some((bytes, section)) if size != 0 && !name.is_empty() => {
                ranges
                    .entry((address, size))
                    .or_insert_with(|| Region {
                        address,
                        bytes,
                        section: section.into(),
                        names: BTreeSet::new(),
                        is_plt: false,
                    })
                    .names
                    .insert(name.into());
            }
            _ => {
                let reason = if size == 0 { "zero-size" } else { "unusable" };
                gaps.push(SymbolGap::new(
                    address,
                    size,
                    BTreeSet::from([name.into()]),
                    reason,
                ));
            }
        }
    }
    if records == 0 {
        return Err("missing defined function records in .symtab".into());
    }

    let mut sorted = ranges.into_values().peekable();
    let mut prior_end = 0;
    let mut regions = Vec::new();
    while let Some(span) = sorted.next() {
        let overlaps =
            span.address < prior_end || sorted.peek().is_some_and(|next| next.address < span.end());
        prior_end = prior_end.max(span.end());
        if overlaps {
            gaps.push(SymbolGap::new(
                span.address,
                span.bytes.len() as u64,
                span.names,
                "overlap",
            ));
        } else {
            regions.push(span);
        }
    }
    gaps.sort_by(|a, b| (&a.address, a.size, &a.names).cmp(&(&b.address, b.size, &b.names)));
    Ok((records, regions, gaps))
}

fn dynamic_name(file: &Elf<'_>, index: object::SymbolIndex) -> Result<String> {
    let object::File::Elf64(file) = file else {
        return Err("expected ELF64".into());
    };
    let symbols = file.elf_dynamic_symbol_table();
    let sym = symbols.symbol(index)?;
    let name = std::str::from_utf8(sym.name(file.endian(), symbols.strings())?)?;
    if let Some(versions) = file
        .elf_section_table()
        .versions(file.endian(), file.data())?
    {
        let index = versions.version_index(file.endian(), index);
        if let Some(version) = versions.version(index)? {
            return Ok(format!("{name}@{}", std::str::from_utf8(version.name())?));
        }
    }
    Ok(name.into())
}

type Got = BTreeMap<u64, String>;

fn relocations(file: &Elf<'_>) -> Result<(Vec<Reloc>, Got)> {
    let mut rows = Vec::new();
    let mut got = BTreeMap::new();
    for (address, reloc) in file.dynamic_relocations().into_iter().flatten() {
        let RelocationFlags::Elf { r_type } = reloc.flags() else {
            unreachable!("validated ELF");
        };
        let symbol = if let RelocationTarget::Symbol(index) = reloc.target() {
            let symbol = file
                .dynamic_symbol_table()
                .ok_or("missing .dynsym")?
                .symbol_by_index(index)?;
            let name = dynamic_name(file, index)?;
            if matches!(r_type, elf::R_X86_64_JUMP_SLOT | elf::R_X86_64_GLOB_DAT) {
                got.insert(address, name.clone());
            }
            Some(DynamicSymbol {
                name,
                undefined: symbol.is_undefined(),
                value: symbol.address(),
            })
        } else {
            None
        };
        rows.push(Reloc {
            address,
            kind: r_type,
            addend: reloc.addend(),
            symbol,
        });
    }
    rows.sort_by_key(|row| (row.address, row.kind, row.addend));
    Ok((rows, got))
}

fn linker_regions<'a>(file: &Elf<'a>, got: &Got) -> Result<Vec<Region<'a>>> {
    let mut regions = Vec::new();
    for section in file.sections() {
        let name = section.name()?;
        let is_plt = matches!(name, ".plt" | ".plt.got" | ".plt.sec");
        if !is_plt && !matches!(name, ".init" | ".fini") {
            continue;
        }
        let start = section.address();
        let bytes = executable_bytes(file, &section, start, section.size())
            .ok_or("linker section outside file-backed executable segment")?;
        let mut starts = BTreeMap::from([(start, name.to_owned())]);
        if is_plt {
            // Same plain and ENDBR64 thunk signatures as the comparison analyzer.
            let mut endbr = None;
            for instr in decode(bytes, start) {
                if instr.is_invalid() {
                    break;
                }
                if instr.flow_control() == FlowControl::IndirectBranch {
                    if let Some(symbol) = rip_memory_address(&instr).and_then(|slot| got.get(&slot))
                    {
                        let entry = endbr
                            .filter(|(_, end)| *end == instr.ip())
                            .map_or(instr.ip(), |(entry, _)| entry);
                        starts.insert(entry, format!("{symbol}@plt"));
                    }
                }
                endbr =
                    (instr.mnemonic() == Mnemonic::Endbr64).then(|| (instr.ip(), instr.next_ip()));
            }
        }

        let mut starts = starts.into_iter().peekable();
        while let Some((address, label)) = starts.next() {
            let end = starts
                .peek()
                .map_or(start + bytes.len() as u64, |(next, _)| *next);
            regions.push(Region {
                address,
                bytes: &bytes[(address - start) as usize..(end - start) as usize],
                section: name.into(),
                names: BTreeSet::from([label]),
                is_plt,
            });
        }
    }
    Ok(regions)
}
