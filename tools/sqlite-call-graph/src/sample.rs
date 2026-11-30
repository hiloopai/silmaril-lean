use crate::elf::{decode, Image};
use crate::graph::{va_id, Graph, Kind, Mode, Site};
use crate::{hex, sha256, va, Result, DIGEST};
use iced_x86::{Code, FlowControl};
use serde::Serialize;
use std::collections::BTreeMap;

const MODEL: &str = "open9-retired-near-call-common-bias/v1";
const SCOPE: &str = "sqlite-btree-parse-cell-no-payload-one-byte-first-return/v1";
const CALL_OFFSET: usize = 0xa;
const CALL: u64 = CALLER.start + CALL_OFFSET as u64;
const CALLER: Window = Window {
    start: 0x117b0,
    end: 0x117e2,
    symbol: "btreeParseCellPtrNoPayload",
    sha256: "e51e80745b69d060c89aa80ab417ec3c4214e13adbdfd07eac96f6c677acdef0",
};
const CALLEE: Window = Window {
    start: 0x10a40,
    end: 0x10a78,
    symbol: "sqlite3GetVarint",
    sha256: "98d4342657a0a7833bdc244b0593229a582dd13bd3a2938b1164e59500a35566",
};

struct Window {
    start: u64,
    end: u64,
    symbol: &'static str,
    sha256: &'static str,
}

impl Window {
    fn bind<'a>(&self, image: &Image<'a>) -> Result<&'a [u8]> {
        let region = image
            .region_at(self.start)
            .filter(|region| {
                region.address == self.start
                    && region.end() >= self.end
                    && region.names.contains(self.symbol)
            })
            .ok_or("sample symbol or window missing")?;
        let bytes = &region.bytes[..(self.end - self.start) as usize];
        if sha256(bytes) != self.sha256 {
            return Err(format!("sample window digest mismatch for {}", self.symbol).into());
        }
        Ok(bytes)
    }
}

#[derive(Serialize)]
struct WindowEvidence {
    symbol: &'static str,
    start: String,
    end: String,
    sha256: &'static str,
}

impl From<Window> for WindowEvidence {
    fn from(window: Window) -> Self {
        Self {
            symbol: window.symbol,
            start: va(window.start),
            end: va(window.end),
            sha256: window.sha256,
        }
    }
}

#[derive(Serialize)]
pub struct Evidence {
    artifact_sha256: &'static str,
    model_id: &'static str,
    scope_id: &'static str,
    windows: [WindowEvidence; 2],
    call_site: String,
    call_bytes: String,
    continuation: String,
    immediate_target: String,
    premise_source: &'static str,
}

fn rel32_call_target(site: u64, bytes: &[u8]) -> Result<u64> {
    let [0xe8, a, b, c, d] = *bytes else {
        return Err("expected five-byte E8 rel32 call".into());
    };
    let displacement = i32::from_le_bytes([a, b, c, d]);
    Ok(site
        .wrapping_add(5)
        .wrapping_add_signed(i64::from(displacement)))
}

fn check_target(site: u64, bytes: &[u8], bound_target: u64) -> Result<()> {
    let target = rel32_call_target(site, bytes)?;
    let instr = decode(bytes, site).decode();
    if instr.code() != Code::Call_rel32_64
        || instr.len() != bytes.len()
        || instr.near_branch_target() != target
        || target != bound_target
    {
        return Err("call decode or scoped callee target mismatch".into());
    }
    Ok(())
}

/// Check the call inventory of one placed code window. An expected call uses a
/// window-relative instruction offset and a target in the same address space
/// as the supplied entry.
fn check_window(
    bytes: &[u8],
    entry: u64,
    expected_call: Option<(usize, u64)>,
) -> Result<Option<&[u8]>> {
    let mut call = None;
    for instr in decode(bytes, entry) {
        if instr.is_invalid() {
            return Err("invalid decode in pinned sample window".into());
        }
        if matches!(
            instr.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            let offset = instr.ip().wrapping_sub(entry) as usize;
            let Some((expected_offset, target)) = expected_call else {
                return Err("unexpected call in pinned sample window".into());
            };
            if offset != expected_offset || call.is_some() {
                return Err("unexpected call in pinned sample window".into());
            }
            let encoded = &bytes[offset..offset + instr.len()];
            check_target(instr.ip(), encoded, target)?;
            call = Some(encoded);
        }
    }
    if expected_call.is_some() && call.is_none() {
        return Err("sample CALL missing".into());
    }
    Ok(call)
}

/// Projection for already admitted, successfully retired near CALLs. The source
/// window determines ownership before consulting the graph. Subtraction is in
/// the model's 64-bit address arithmetic, including for out-of-image targets.
fn project_call(bias: u64, pre_pc: u64, post_pc: u64) -> Option<(String, String, String)> {
    let site = pre_pc.wrapping_sub(bias);
    let window = [CALLER, CALLEE]
        .into_iter()
        .find(|w| (w.start..w.end).contains(&site))?;
    Some((
        va_id(window.start),
        va(site),
        va_id(post_pc.wrapping_sub(bias)),
    ))
}

pub fn extract(image: &Image<'_>) -> Result<(Graph, Evidence)> {
    let caller = CALLER.bind(image)?;
    let callee = CALLEE.bind(image)?;
    let target = CALLEE.start;
    let call_bytes = check_window(caller, CALLER.start, Some((CALL_OFFSET, target)))?
        .ok_or("sample CALL missing")?;
    check_window(callee, CALLEE.start, None)?;
    let graph = Graph::new(
        MODEL,
        SCOPE,
        BTreeMap::from([
            (va_id(CALLER.start), CALLER.symbol.into()),
            (va_id(CALLEE.start), CALLEE.symbol.into()),
        ]),
        vec![Site(
            va_id(CALLER.start),
            va(CALL),
            Kind::Call,
            Mode::Finite,
            vec![va_id(target)],
        )],
    );
    graph.validate()?;

    let (caller, site, target_id) = project_call(0, CALL, target).ok_or("sample outside scope")?;
    if !graph.contains(&caller, &site, Kind::Call, &target_id) {
        return Err("sample call not contained".into());
    }
    let evidence = Evidence {
        artifact_sha256: DIGEST,
        model_id: MODEL,
        scope_id: SCOPE,
        windows: [CALLER.into(), CALLEE.into()],
        call_site: va(CALL),
        call_bytes: hex(call_bytes),
        continuation: va(CALL + call_bytes.len() as u64),
        immediate_target: va(target),
        premise_source: "https://github.com/hiloopai/silmaril-lean/pull/5410",
    };
    Ok((graph, evidence))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_placed_window_and_rejects_changed_call_displacement() {
        let bias = 0x100000;
        let entry = CALL - 1 + bias;
        let target = CALLEE.start + bias;
        let mut bytes = [0x90, 0xe8, 0x81, 0xf2, 0xff, 0xff];
        assert_eq!(
            check_window(&bytes, entry, Some((1, target))).unwrap(),
            Some(&bytes[1..])
        );
        assert!(check_window(&bytes, entry, Some((0, target))).is_err());
        assert!(check_window(&bytes, entry, None).is_err());
        assert!(check_window(&bytes[..1], entry, Some((1, target))).is_err());

        bytes[2] = 0x82;
        assert!(check_window(&bytes, entry, Some((1, target))).is_err());
    }

    #[test]
    fn projection_does_not_filter_out_missing_sites_or_wrong_targets() {
        let image = Image::read(include_bytes!(
            "../../../corpus/elf/sqlite/x86_64/libsqlite3.so"
        ))
        .unwrap();
        let (graph, _) = extract(&image).unwrap();
        let bias = 0x100000;
        for (pc, target, contained) in [
            (CALL, CALLEE.start, true),
            (CALL, CALLEE.start + 1, false),
            (CALL + 1, CALLEE.start, false),
            (CALLEE.start, CALLEE.start, false),
        ] {
            let (caller, site, target) = project_call(bias, bias + pc, bias + target).unwrap();
            assert_eq!(
                graph.contains(&caller, &site, Kind::Call, &target),
                contained
            );
        }
        assert!(project_call(bias, bias + CALLER.end, bias + CALLEE.start).is_none());
    }
}
