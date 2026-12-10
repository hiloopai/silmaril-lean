module

public import Silmaril.X86.CPUID.Pages.Schema

/-! # Intel SDM chapter 21, supplemented by the ISA extensions reference

Bit positions are inclusive at the low end. Numeric fields return the
encoded value. See the page survey for editions, units and preconditions.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages.Intel

-- Table 21-11
def legacy : Schema where
  eax := bit_layout% 32 {
    _ : 0 + 8, descriptor1 : 8 + 8, descriptor2 : 16 + 8, descriptor3 : 24 + 8 }
  ebx := bit_layout% 32 {
    descriptor4 : 0 + 8, descriptor5 : 8 + 8, descriptor6 : 16 + 8, descriptor7 : 24 + 8 }
  ecx := bit_layout% 32 {
    descriptor8 : 0 + 8, descriptor9 : 8 + 8, descriptor10 : 16 + 8, descriptor11 : 24 + 8 }
  edx := bit_layout% 32 {
    descriptor12 : 0 + 8, descriptor13 : 8 + 8, descriptor14 : 16 + 8, descriptor15 : 24 + 8 }

/-- Bit 31 invalidates just its own output word. -/
def descriptors (w : CPUIDWords) : Schema where
  eax := if w.eax.toBitVec.getLsbD 31 then reservedWord else legacy.eax
  ebx := if w.ebx.toBitVec.getLsbD 31 then reservedWord else legacy.ebx
  ecx := if w.ecx.toBitVec.getLsbD 31 then reservedWord else legacy.ecx
  edx := if w.edx.toBitVec.getLsbD 31 then reservedWord else legacy.edx

-- Table 21-13
def serial : Schema where
  eax := reservedWord
  ebx := reservedWord
  ecx := bit_layout% 32 { serialLow : 0 + 32 }
  edx := bit_layout% 32 { serialHigh : 0 + 32 }

-- Table 21-14
def cache : Schema where
  eax := bit_layout% 32 {
    cacheType : 0 + 5, cacheLevel : 5 + 3, selfInitializing @ 8, fullyAssociative @ 9,
    _ : 10 + 4, sharingMinusOne : 14 + 12, coreIdsMinusOne : 26 + 6 }
  ebx := bit_layout% 32 {
    lineBytesMinusOne : 0 + 12, partitionsMinusOne : 12 + 10, waysMinusOne : 22 + 10 }
  ecx := bit_layout% 32 { setsMinusOne : 0 + 32 }
  edx := bit_layout% 32 {
    lowerFlushNotGuaranteed @ 0, inclusiveCache @ 1, complexCacheIndexing @ 2, _ : 3 + 29 }

-- Table 21-15
def monitor : Schema where
  eax := bit_layout% 32 { smallestMonitorLineSize : 0 + 16, _ : 16 + 16 }
  ebx := bit_layout% 32 { largestMonitorLineSize : 0 + 16, _ : 16 + 16 }
  ecx := bit_layout% 32 {
    monitorMwaitExtensions @ 0, interruptAsBreakEvent @ 1, _ : 2 + 1, monitorlessMwait @ 3,
    _ : 4 + 28 }
  edx := bit_layout% 32 {
    c0SubStates : 0 + 4, c1SubStates : 4 + 4, c2SubStates : 8 + 4, c3SubStates : 12 + 4,
    c4SubStates : 16 + 4, c5SubStates : 20 + 4, c6SubStates : 24 + 4, c7SubStates : 28 + 4 }

-- Table 21-16 and ISA extensions
def thermal : Schema where
  eax := bit_layout% 32 {
    digitalTempSensor @ 0, turboBoost @ 1, alwaysRunningApicTimer @ 2, _ : 3 + 1,
    powerLimitNotify @ 4, extClockMod @ 5, pkgThermMgmt @ 6, hwp @ 7, hwpInterrupt @ 8,
    hwpActivityWindow @ 9, hwpEpp @ 10, hwpRequestPkg @ 11, _ : 12 + 1, hdc @ 13,
    turboBoostMax @ 14, hwpCap @ 15, hwpPeciOverride @ 16, flexibleHwp @ 17,
    hwpRequestFastAccess @ 18, hwFeedback @ 19, hwpRequestIgnoreIdle @ 20, _ : 21 + 1,
    hwpCtl @ 22, threadDirector @ 23, directedPkgThermInt @ 24, hfiInitTable @ 25,
    _ : 26 + 6 }
  ebx := bit_layout% 32 { dtsNumIntThresholds : 0 + 4, _ : 4 + 28 }
  ecx := bit_layout% 32 {
    hwFeedbackCap @ 0, _ : 1 + 2, energyPerfBias @ 3, _ : 4 + 4, hwFeedbackNumClasses : 8 + 8,
    _ : 16 + 16 }
  edx := bit_layout% 32 {
    hwFeedbackCaps : 0 + 8, hwFeedbackTableSize : 8 + 4, _ : 12 + 4,
    hwFeedbackTableIndex : 16 + 16 }

-- Table 21-18 through 21-21
def features0 : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := bit_layout% 32 {
    fsgsbase @ 0, tscAdjust @ 1, sgx @ 2, bmi1 @ 3, hle @ 4, avx2 @ 5, fdpExcptnOnly @ 6,
    smep @ 7, bmi2 @ 8, erms @ 9, invpcid @ 10, rtm @ 11, rdtM @ 12, fcsFdsDeprecation @ 13,
    mpx @ 14, rdtA @ 15, avx512f @ 16, avx512dq @ 17, rdseed @ 18, adx @ 19, smap @ 20,
    avx512Ifma @ 21, _ : 22 + 1, clflushopt @ 23, clwb @ 24, intelProcTrace @ 25, avx512pf @ 26,
    avx512er @ 27, avx512cd @ 28, sha @ 29, avx512bw @ 30, avx512vl @ 31 }
  ecx := bit_layout% 32 {
    prefetchwt1 @ 0, avx512vbmi @ 1, umip @ 2, pku @ 3, ospke @ 4, waitpkg @ 5, avx512vbmi2 @ 6,
    cetSs @ 7, gfni @ 8, vaes @ 9, vpclmulqdq @ 10, avx512Vnni @ 11, avx512Bitalg @ 12,
    tmeEn @ 13, avx512Vpopcntdq @ 14, _ : 15 + 1, la57 @ 16, mpxMawau : 17 + 5, rdpid @ 22,
    keyLocker @ 23, busLockDetect @ 24, cldemote @ 25, _ : 26 + 1, movdiri @ 27, movdir64b @ 28,
    enqcmd @ 29, sgxLc @ 30, pks @ 31 }
  edx := bit_layout% 32 {
    _ : 0 + 1, sgxKeys @ 1, avx5124Vnniw @ 2, avx5124Fmaps @ 3, fastShortRepMovsb @ 4, uintr @ 5,
    _ : 6 + 2, avx512Vp2Intersect @ 8, mcuOptCtrl @ 9, mdClear @ 10, rtmAlwaysAbort @ 11,
    _ : 12 + 1, rtmForceAbort @ 13, serialize @ 14, hybrid @ 15, tsxldtrk @ 16, _ : 17 + 1,
    pconfig @ 18, archLbrs @ 19, cetIbt @ 20, _ : 21 + 1, amxBf16 @ 22, avx512fp16 @ 23,
    amxTile @ 24, amxInt8 @ 25, ibrsIbpb @ 26, specCtrlStPredictors @ 27, l1dFlushInterface @ 28,
    archCapabilities @ 29, coreCapabilities @ 30, specCtrlSsbd @ 31 }

-- Table 21-22 through 21-25 and ISA extensions
def features1 : Schema where
  eax := bit_layout% 32 {
    sha512 @ 0, sm3 @ 1, sm4 @ 2, raoInt @ 3, avxVnni @ 4, avx512Bf16 @ 5, lass @ 6,
    cmpccxadd @ 7, archPerfmonExt @ 8, _ : 9 + 1, fastRepMovsb @ 10, fastRepStosb @ 11,
    fastRepCmpsbScasb @ 12, _ : 13 + 4, fred @ 17, lkgs @ 18, wrmsrns @ 19, nmiSrc @ 20,
    amxFp16 @ 21, hreset @ 22, avxIfma @ 23, _ : 24 + 2, lam @ 26, msrlist @ 27, _ : 28 + 2,
    invdDisablePostBiosDone @ 30, movrs @ 31 }
  ebx := bit_layout% 32 { ppin @ 0, pbndkb @ 1, _ : 2 + 1, cpuidmaxvalLimRmv @ 3, _ : 4 + 28 }
  ecx := bit_layout% 32 {
    rdtMAsym @ 0, rdtAAsym @ 1, _ : 2 + 3, msrImm @ 5, _ : 6 + 2, socCapabilities @ 8,
    _ : 9 + 23 }
  edx := bit_layout% 32 {
    _ : 0 + 4, avxVnniInt8 @ 4, avxNeConvert @ 5, _ : 6 + 2, amxComplex @ 8, _ : 9 + 1,
    avxVnniInt16 @ 10, _ : 11 + 3, prefetchi @ 14, userMsr @ 15, _ : 16 + 1, uiretUif @ 17,
    cetSss @ 18, avx10 @ 19, _ : 20 + 1, apxF @ 21, secTeeAttestation @ 22, mwait @ 23,
    slsm @ 24, _ : 25 + 7 }

-- Table 21-26 and 21-27 and ISA extensions
def features2 : Schema where
  eax := reservedWord
  ebx := reservedWord
  ecx := reservedWord
  edx := bit_layout% 32 {
    psfd @ 0, ipredCtrl @ 1, rrsbaCtrl @ 2, ddpdU @ 3, bhiCtrl @ 4, mcdtNo @ 5,
    ucLockDisable @ 6, monitorMitgNo @ 7, _ : 8 + 1, ssbdPsfdUS @ 9, _ : 10 + 22 }

-- Table 21-29
def dca : Schema where
  eax := bit_layout% 32 { platformDcaCap : 0 + 32 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- Table 21-30
def perfmon : Schema where
  eax := bit_layout% 32 {
    version : 0 + 8, numGpCtrs : 8 + 8, gpCtrWidth : 16 + 8, eventEnumLength : 24 + 8 }
  ebx := bit_layout% 32 {
    coreCycNa @ 0, instrRetNa @ 1, refCycNa @ 2, llcCycNa @ 3, llcMissesNa @ 4, brInstrRetNa @ 5,
    brMispredRetNa @ 6, slotsNa @ 7, backendNa @ 8, badspecNa @ 9, frontendNa @ 10,
    retiringNa @ 11, lbrInsertsNa @ 12, _ : 13 + 19 }
  ecx := bit_layout% 32 { fixedCtrMask : 0 + 32 }
  edx := bit_layout% 32 {
    numFixedCtr : 0 + 5, fixedCtrWidth : 5 + 8, _ : 13 + 2, anythreadDeprecation @ 15,
    slotsPerCyc : 16 + 4, _ : 20 + 12 }

-- Table 21-31 and 21-70
def topology : Schema where
  eax := bit_layout% 32 { shiftRight : 0 + 5, _ : 5 + 27 }
  ebx := bit_layout% 32 { logicalProcessors : 0 + 16, _ : 16 + 16 }
  ecx := bit_layout% 32 { levelNumber : 0 + 8, levelType : 8 + 8, _ : 16 + 16 }
  edx := bit_layout% 32 { x2ApicId : 0 + 32 }

-- Table 21-34 and ISA extensions
def xcr0 : Schema where
  eax := bit_layout% 32 {
    x87 @ 0, sseState @ 1, avxState @ 2, mpxBndregs @ 3, mpxBndcsr @ 4, avx512Opmask @ 5,
    avx512ZmmHi256 @ 6, avx512Hi16Zmm @ 7, _ : 8 + 1, pkru @ 9, _ : 10 + 7, amxTilecfg @ 17,
    amxTiledata @ 18, apxEgprs @ 19, _ : 20 + 12 }
  ebx := bit_layout% 32 { enabledBytes : 0 + 32 }
  ecx := bit_layout% 32 { maximumBytes : 0 + 32 }
  edx := bit_layout% 32 { validXcr0Upper32 : 0 + 32 }

-- Table 21-35
def xss : Schema where
  eax := bit_layout% 32 { xsaveopt @ 0, xsavec @ 1, xgetbv1 @ 2, xsaves @ 3, xfd @ 4, _ : 5 + 27 }
  ebx := bit_layout% 32 { compactedBytes : 0 + 32 }
  ecx := bit_layout% 32 {
    _ : 0 + 8, pt @ 8, _ : 9 + 1, pasid @ 10, cetU @ 11, cetS @ 12, hdc @ 13, uintr @ 14,
    lbr @ 15, hwp @ 16, _ : 17 + 15 }
  edx := reservedWord

-- Table 21-36
def component : Schema where
  eax := bit_layout% 32 { componentSize : 0 + 32 }
  ebx := bit_layout% 32 { componentOffset : 0 + 32 }
  ecx := bit_layout% 32 { compSup @ 0, comp64BAligned @ 1, compXfd @ 2, _ : 3 + 29 }
  edx := reservedWord

-- Table 21-38
def monitoring : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 { maxRmid : 0 + 32 }
  ecx := reservedWord
  edx := bit_layout% 32 { _ : 0 + 1, l3Mon @ 1, _ : 2 + 30 }

-- Table 21-39
def l3Monitoring : Schema where
  eax := bit_layout% 32 { ctrWidth : 0 + 8, rdtMOvf @ 8, ioRdtCmt @ 9, ioRdtMbm @ 10, _ : 11 + 21 }
  ebx := bit_layout% 32 { convFactor : 0 + 32 }
  ecx := bit_layout% 32 { maxRmidL3 : 0 + 32 }
  edx := bit_layout% 32 { cmtL3Occup @ 0, mbmL3Total @ 1, mbmL3Local @ 2, _ : 3 + 29 }

-- Table 21-40
def allocation : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 {
    _ : 0 + 1, catL3 @ 1, catL2 @ 2, mba @ 3, _ : 4 + 1, cba @ 5, resourcePriority @ 6,
    _ : 7 + 25 }
  ecx := reservedWord
  edx := reservedWord

-- Table 21-41
def catL3 : Schema where
  eax := bit_layout% 32 { catL3BitmaskLength : 0 + 5, _ : 5 + 27 }
  ebx := bit_layout% 32 { catL3Contention : 0 + 32 }
  ecx := bit_layout% 32 {
    _ : 0 + 1, catL3Noncpu @ 1, catL3Cdp @ 2, catL3Noncontig @ 3, _ : 4 + 28 }
  edx := bit_layout% 32 { catL3MaxClos : 0 + 16, _ : 16 + 16 }

-- Table 21-42
def catL2 : Schema where
  eax := bit_layout% 32 { catL2BitmaskLength : 0 + 5, _ : 5 + 27 }
  ebx := bit_layout% 32 { catL2Contention : 0 + 32 }
  ecx := bit_layout% 32 { _ : 0 + 2, catL2Cdp @ 2, catL2Noncontig @ 3, _ : 4 + 28 }
  edx := bit_layout% 32 { catL2MaxClos : 0 + 16, _ : 16 + 16 }

-- Table 21-43
def mba : Schema where
  eax := bit_layout% 32 { mbaMax : 0 + 12, _ : 12 + 20 }
  ebx := reservedWord
  ecx := bit_layout% 32 { perThreadMba @ 0, _ : 1 + 1, mbaLinear @ 2, _ : 3 + 29 }
  edx := bit_layout% 32 { mbaMaxClos : 0 + 16, _ : 16 + 16 }

-- Table 21-44
def cba : Schema where
  eax := bit_layout% 32 { cbaMaxLevels : 0 + 8, bwScope : 8 + 4, _ : 12 + 20 }
  ebx := reservedWord
  ecx := bit_layout% 32 { _ : 0 + 3, cbaLinear @ 3, _ : 4 + 28 }
  edx := bit_layout% 32 { cbaMaxClos : 0 + 16, _ : 16 + 16 }

-- Table 21-45
def priority : Schema where
  eax := bit_layout% 32 { threadEnable @ 0, packageEnable @ 1, _ : 2 + 30 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- Table 21-47
def sgx : Schema where
  eax := bit_layout% 32 {
    sgx1 @ 0, sgx2 @ 1, _ : 2 + 5, everifyreport2 @ 7, _ : 8 + 2, eupdatesvn @ 10, edeccssa @ 11,
    _ : 12 + 20 }
  ebx := bit_layout% 32 { miscselect : 0 + 32 }
  ecx := reservedWord
  edx := bit_layout% 32 { maxEnclaveSizeNot64 : 0 + 8, maxEnclaveSize64 : 8 + 8, _ : 16 + 16 }

-- Table 21-48
def attributes : Schema where
  eax := bit_layout% 32 { attributes0 : 0 + 32 }
  ebx := bit_layout% 32 { attributes1 : 0 + 32 }
  ecx := bit_layout% 32 { attributes2 : 0 + 32 }
  edx := bit_layout% 32 { attributes3 : 0 + 32 }

-- Table 21-49
def epc : Schema where
  eax := bit_layout% 32 { subleafType : 0 + 4, _ : 4 + 8, epcSectionAddrLow : 12 + 20 }
  ebx := bit_layout% 32 { epcSectionAddrHigh : 0 + 20, _ : 20 + 12 }
  ecx := bit_layout% 32 { epcSectionProperty : 0 + 4, _ : 4 + 8, epcSectionSizeLow : 12 + 20 }
  edx := bit_layout% 32 { epcSectionSizeHigh : 0 + 20, _ : 20 + 12 }

-- Table 21-51
def traceMain : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := bit_layout% 32 {
    cr3Filter @ 0, cycAcc @ 1, ipFilter @ 2, mtc @ 3, ptwrite @ 4, pwrEvtTrace @ 5,
    pmiPreserve @ 6, eventTrace @ 7, tntDis @ 8, pttt @ 9, _ : 10 + 22 }
  ecx := bit_layout% 32 {
    topaout @ 0, mentry @ 1, snglRngOut @ 2, traceTransportSubsystem @ 3, _ : 4 + 27, lip @ 31 }
  edx := reservedWord

-- Table 21-52
def traceRanges : Schema where
  eax := bit_layout% 32 {
    rangecnt : 0 + 3, _ : 3 + 5, triggerCfgCnt : 8 + 3, _ : 11 + 5, mtcRate : 16 + 16 }
  ebx := bit_layout% 32 { cycThresholds : 0 + 16, psbRate : 16 + 16 }
  ecx := bit_layout% 32 {
    icnt @ 0, triggerPause @ 1, _ : 2 + 13, triggerDrMatch @ 15, _ : 16 + 16 }
  edx := reservedWord

-- Table 21-53
def timing : Schema where
  eax := bit_layout% 32 { denominator : 0 + 32 }
  ebx := bit_layout% 32 { numerator : 0 + 32 }
  ecx := bit_layout% 32 { crystalHz : 0 + 32 }
  edx := reservedWord

-- Table 21-54
def frequency : Schema where
  eax := bit_layout% 32 { baseMHz : 0 + 16, _ : 16 + 16 }
  ebx := bit_layout% 32 { maximumMHz : 0 + 16, _ : 16 + 16 }
  ecx := bit_layout% 32 { busMHz : 0 + 16, _ : 16 + 16 }
  edx := reservedWord

-- Table 21-55
def soc : Schema where
  eax := bit_layout% 32 { maxSocidIndex : 0 + 32 }
  ebx := bit_layout% 32 { socVendorId : 0 + 16, isVendorScheme @ 16, _ : 17 + 15 }
  ecx := bit_layout% 32 { projectId : 0 + 32 }
  edx := bit_layout% 32 { steppingId : 0 + 32 }

-- Table 21-60
def translationMain : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := reservedWord
  ecx := reservedWord
  edx := bit_layout% 32 { translationType : 0 + 5, _ : 5 + 27 }

-- Table 21-61
def translation : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 {
    pages4KbEntries @ 0, pages2MbEntries @ 1, pages4MbEntries @ 2, pages1GbEntries @ 3,
    _ : 4 + 4, partitioning : 8 + 3, _ : 11 + 5, numWays : 16 + 16 }
  ecx := bit_layout% 32 { numSets : 0 + 32 }
  edx := bit_layout% 32 {
    translationType : 0 + 5, levelNumber : 5 + 3, fullyAssociative @ 8, _ : 9 + 5,
    sharingMinusOne : 14 + 12, _ : 26 + 6 }

-- Table 21-62
def keyLocker : Schema where
  eax := bit_layout% 32 {
    cpl0Restrict @ 0, noEncryptRestrict @ 1, noDecryptRestrict @ 2, _ : 3 + 29 }
  ebx := bit_layout% 32 {
    aeskle @ 0, _ : 1 + 1, aesWide @ 2, _ : 3 + 1, iwkeybackup @ 4, _ : 5 + 27 }
  ecx := bit_layout% 32 { nobackup @ 0, randIwkey @ 1, _ : 2 + 30 }
  edx := reservedWord

-- Table 21-63
def hybrid : Schema where
  eax := bit_layout% 32 { coreNativeModelId : 0 + 24, coreType : 24 + 8 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- Table 21-65
def pconfigTargets : Schema where
  eax := bit_layout% 32 { subleafType : 0 + 12, _ : 12 + 20 }
  ebx := bit_layout% 32 { targetIdentifier1 : 0 + 32 }
  ecx := bit_layout% 32 { targetIdentifier2 : 0 + 32 }
  edx := bit_layout% 32 { targetIdentifier3 : 0 + 32 }

-- Table 21-66
def lbr : Schema where
  eax := bit_layout% 32 {
    lbrDepthValues : 0 + 8, _ : 8 + 22, deepCStateReset @ 30, ipValuesContainLip @ 31 }
  ebx := bit_layout% 32 { cplFiltering @ 0, branchFiltering @ 1, callStackMode @ 2, _ : 3 + 29 }
  ecx := bit_layout% 32 {
    mispredictBit @ 0, timedLbrs @ 1, branchTypeFieldSupported @ 2, _ : 3 + 13,
    eventLoggingBitmap : 16 + 4, _ : 20 + 12 }
  edx := reservedWord

-- Table 21-67
def tile : Schema where
  eax := bit_layout% 32 { maxPalette : 0 + 32 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- Table 21-68
def palette : Schema where
  eax := bit_layout% 32 { totalTileBytes : 0 + 16, bytesPerTile : 16 + 16 }
  ebx := bit_layout% 32 { bytesPerRow : 0 + 16, maxNames : 16 + 16 }
  ecx := bit_layout% 32 { maxRows : 0 + 16, _ : 16 + 16 }
  edx := reservedWord

-- Table 21-69 and ISA extensions
def tmul : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := bit_layout% 32 { tmulMaxk : 0 + 8, tmulMaxn : 8 + 16, _ : 24 + 8 }
  ecx := reservedWord
  edx := reservedWord

-- Table 21-72
def historyReset : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := bit_layout% 32 { threadDirectorHreset @ 0, _ : 1 + 31 }
  ecx := reservedWord
  edx := reservedWord

-- Table 21-74 and ISA extensions
def perfmonExt : Schema where
  eax := bit_layout% 32 { subleafMask : 0 + 32 }
  ebx := bit_layout% 32 { unitmask2 @ 0, eq @ 1, rdpmcUsrDisable @ 2, _ : 3 + 29 }
  ecx := bit_layout% 32 { slotsPerCyc : 0 + 8, _ : 8 + 24 }
  edx := reservedWord

-- Table 21-75
def counters : Schema where
  eax := bit_layout% 32 { gpCounters : 0 + 32 }
  ebx := bit_layout% 32 { fixedCounters : 0 + 32 }
  ecx := reservedWord
  edx := reservedWord

-- Table 21-76
def reload : Schema where
  eax := bit_layout% 32 { acrGpReload : 0 + 32 }
  ebx := bit_layout% 32 { acrFixedReload : 0 + 32 }
  ecx := bit_layout% 32 { acrGpTrigger : 0 + 32 }
  edx := bit_layout% 32 { acrFixedTrigger : 0 + 32 }

-- Table 21-77
def events : Schema where
  eax := bit_layout% 32 {
    coreCyc @ 0, instrRet @ 1, refCyc @ 2, llcRef @ 3, llcMisses @ 4, brInstrRet @ 5,
    brMispredRet @ 6, slots @ 7, backend @ 8, badspec @ 9, frontend @ 10, retiring @ 11,
    lbrInserts @ 12, _ : 13 + 19 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- Table 21-78
def pebsFormat : Schema where
  eax := reservedWord
  ebx := bit_layout% 32 {
    _ : 0 + 3, allowInRecord @ 3, cntr : 4 + 4, lbr : 8 + 2, _ : 10 + 6, xer : 16 + 8,
    _ : 24 + 5, gpr @ 29, aux @ 30, _ : 31 + 1 }
  ecx := reservedWord
  edx := reservedWord

-- Table 21-79
def pebs : Schema where
  eax := bit_layout% 32 { gpPebs : 0 + 32 }
  ebx := bit_layout% 32 { gpPdist : 0 + 32 }
  ecx := bit_layout% 32 { fixedPebs : 0 + 32 }
  edx := bit_layout% 32 { fixedPdist : 0 + 32 }

-- Table 21-80
def avx10 : Schema where
  eax := bit_layout% 32 { maxSubleaf : 0 + 32 }
  ebx := bit_layout% 32 { vectorIsaVersion : 0 + 8, _ : 8 + 24 }
  ecx := reservedWord
  edx := reservedWord

-- Table 21-89
def extendedMaximum : Schema where
  eax := bit_layout% 32 { maximum : 0 + 32 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

-- Table 21-90
def extendedFeatures : Schema where
  eax := reservedWord
  ebx := reservedWord
  ecx := bit_layout% 32 {
    lahfSahf @ 0, _ : 1 + 4, lzcnt @ 5, _ : 6 + 2, prefetchw @ 8, _ : 9 + 23 }
  edx := bit_layout% 32 {
    _ : 0 + 11, syscall @ 11, _ : 12 + 8, nx @ 20, _ : 21 + 5, page1GB @ 26, rdtscp @ 27,
    _ : 28 + 1, longMode @ 29, _ : 30 + 2 }

-- Table 21-95
def l2 : Schema where
  eax := reservedWord
  ebx := reservedWord
  ecx := bit_layout% 32 {
    l2LineSize : 0 + 8, _ : 8 + 4, l2Associativity : 12 + 4, l2SizeKB : 16 + 16 }
  edx := reservedWord

-- Table 21-97
def power : Schema where
  eax := reservedWord
  ebx := reservedWord
  ecx := reservedWord
  edx := bit_layout% 32 { _ : 0 + 8, invariantTsc @ 8, _ : 9 + 23 }

-- Table 21-98
def addressWidth : Schema where
  eax := bit_layout% 32 {
    physicalAddressBits : 0 + 8, linearAddressBits : 8 + 8, guestPhysicalAddressBits : 16 + 8,
    _ : 24 + 8 }
  ebx := bit_layout% 32 { _ : 0 + 9, wbnoinvd @ 9, _ : 10 + 22 }
  ecx := reservedWord
  edx := reservedWord

-- ISA extensions reference, 1EH.1 and 24H.1
def amx : Schema where
  eax := bit_layout% 32 {
    amxInt8 @ 0, amxBf16 @ 1, amxComplex @ 2, amxFp16 @ 3, amxFp8 @ 4,
    _ : 5 + 2, amxAvx512 @ 7, amxMovrs @ 8, _ : 9 + 23 }
  ebx := reservedWord
  ecx := reservedWord
  edx := reservedWord

def avx10Aux : Schema where
  eax := reservedWord
  ebx := reservedWord
  ecx := bit_layout% 32 { _ : 0 + 2, avx10V1Aux @ 2, _ : 3 + 4, vpMldsabflydq @ 7, _ : 8 + 24 }
  edx := reservedWord

/-- SDM 21-38 through 21-45 and 21-81 through 21-88 have parallel bit
    positions. The asymmetric leaves must be read on each logical processor. -/
def allocation? : Nat → Option Schema
  | 0 => some allocation
  | 1 => some catL3
  | 2 => some catL2
  | 3 => some mba
  | 5 => some cba
  | 6 => some priority
  | _ => none

/-- Lookup checks the subleaf and, for heterogeneous records, the type tag.
    A layout describes positions, independently of a machine's support bitmap. -/
def schema? (id : PageId) (n : Nat) (w : CPUIDWords) : Option Schema :=
  match id, n with
  | .maximumBasic, _ => some Schema.vendor
  | .versionInfo, _ => some Schema.version
  | .legacyCacheDescriptors, _ => some (descriptors w)
  | .serialNumber, _ => some serial
  | .deterministicCache, _ => some cache
  | .monitor, _ => some monitor
  | .thermal, _ => some thermal
  | .structuredFeatures, 0 => some features0
  | .structuredFeatures, 1 => some features1
  | .structuredFeatures, 2 => some features2
  | .directCacheAccess, _ => some dca
  | .perfmon, _ => some perfmon
  | .topology, _ | .topologyV2, _ => some topology
  | .xsave, 0 => some xcr0
  | .xsave, 1 => some xss
  | .xsave, i => if i ≤ 62 then some component else none
  | .platformQuality, 0 | .asymmetricMonitoring, 0 => some monitoring
  | .platformQuality, 1 | .asymmetricMonitoring, 1 => some l3Monitoring
  | .allocation, i | .asymmetricAllocation, i => allocation? i
  | .sgx, 0 => some sgx
  | .sgx, 1 => some attributes
  | .sgx, _ =>
    if w.eax &&& 0xf == 1 then some epc
    else some { eax := bit_layout% 32 { subleafType : 0 + 4 } }
  | .processorTrace, 0 => some traceMain
  | .processorTrace, 1 => some traceRanges
  | .timing, _ => some timing
  | .processorFrequency, _ => some frequency
  | .soc, 0 => some soc
  | .soc, i => if i ≤ 3 then some Schema.brand else none
  | .deterministicAddressTranslation, 0 => some translationMain
  | .deterministicAddressTranslation, _ => some translation
  | .keyLocker, _ => some keyLocker
  | .hybrid, 0 => some hybrid
  | .pconfig, _ =>
    if w.eax &&& 0xfff == 1 then some pconfigTargets
    else some { eax := bit_layout% 32 { subleafType : 0 + 12 } }
  | .lbr, _ => some lbr
  | .tile, 0 => some tile
  | .tile, 1 => some palette
  | .tmul, 0 => some tmul
  | .tmul, 1 => some amx
  | .historyReset, 0 => some historyReset
  | .tdx, 0 => some { Schema.vendor with eax := unlistedWord }
  | .extendedPerfmon, 0 => some perfmonExt
  | .extendedPerfmon, 1 => some counters
  | .extendedPerfmon, 2 => some reload
  | .extendedPerfmon, 3 => some events
  | .extendedPerfmon, 4 => some pebsFormat
  | .extendedPerfmon, 5 => some pebs
  | .avx10, 0 => some avx10
  | .avx10, 1 => some avx10Aux
  | .extendedMaximum, _ => some extendedMaximum
  | .extendedFeatures, _ => some extendedFeatures
  | .brandString0, _ | .brandString1, _ | .brandString2, _ => some Schema.brand
  | .extendedCacheInfo, _ => some l2
  | .powerManagement, _ => some power
  | .addressWidth, _ => some addressWidth
  | _, _ => none

end Silmaril.X86.CPUID.Pages.Intel
