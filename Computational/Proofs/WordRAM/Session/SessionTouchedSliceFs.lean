/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs  -- proof-setup: allow-public-import re-exports clamped/flat sLayPt deserializers and wireOtccaChalSerCode_serFOKT
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt  -- proof-setup: allow-public-import re-exports Fs QueryCodeOKOnHT, ExtOKCHaltOn, and GenOKCHT
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase  -- proof-setup: allow-public-import re-exports TSerIT, Fs CodecCode DesOKT/SerNatOKPT, and concrete phase closers

/-!
# Closed Concrete `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` & Phase Closers for Slice `s2` (`SessionTouchedSliceFs`)

**Not trusted.** Re-export facade preserving all externally used public declarations of
`SessionTouchedSliceFs` across `SessionTouchedSliceFsCodecs`, `SessionTouchedSliceFsExt`, and
`SessionTouchedSliceFsPhase` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs

export SessionTouchedSliceFsCodecs (
  desFOKNT_mono_tD sLayPt_desFOKNT_flat wireOtccaChalSerCode_serFOKT)

export SessionTouchedSliceFsExt (
  keep_fp_st_ok slotOtccaEC_extOKCHaltOn saltPrfEC_extOKCHaltOn fsCoinEC_extOKCHaltOn RedGenOK1HT)
export SessionTouchedSliceFsExt (RedGenOK2HT dynPubRed_genHT dynLWireRed_genHT)

export SessionTouchedSliceFsPhase (TSerIT ofNSerI_t tserProd_t tserOpt_t tserList_t)
export SessionTouchedSliceFsPhase (
  serNatOKPT_of_nwTSerCode flatNSer_nserIT fsRecvStTSer_t fsPubRTSer_t phaseDesCode_desOKT)
export SessionTouchedSliceFsPhase (
  fsSlotCC_desOKT_bool dynFsSlotCC_desOKT_rIn fsSlotCC_serNatOKPT_unit
  fsSlotCC_serNatOKPT_bool fsSlotCC_serNatOKPT_R)
export SessionTouchedSliceFsPhase (fsRatchetCCI fsRatchetCCP fsRatchetCCC fsRatchetCCR fsRatchetCCO)
export SessionTouchedSliceFsPhase (
  fsRatchetCCF fsRatchet2StageRC_eq fsRatchetCCI_serNatOKPT fsRatchetCCP_serNatOKPT
  fsRatchetCCC_desOKT)
export SessionTouchedSliceFsPhase (
  fsRatchetCCC_serNatOKPT fsRatchetCCR_desOKT fsRatchetCCR_serNatOKPT fsRatchetCCO_serNatOKPT
  fsRatchetCCF_desOKT)
export SessionTouchedSliceFsPhase (fsRatchetCCF_serNatOKPT)

namespace TSerIT
export SessionTouchedSliceFsPhase.TSerIT (detBT)
end TSerIT

end Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
