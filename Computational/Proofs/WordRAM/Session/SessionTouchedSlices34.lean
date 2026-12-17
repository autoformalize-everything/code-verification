/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import re-exports RAMPhaseRawHaltsAt and raw phase upgraders
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import re-exports clamped/tight deserializers and shared Fig8/OuterDF query combinators
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes  -- proof-setup: allow-public-import re-exports Slices s3 and s4 per-op QueryCodeOKOnHT and ExtOKCHaltOn
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8  -- proof-setup: allow-public-import re-exports Slice s3 Fig8 phase codecs and 3-phase closers
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF  -- proof-setup: allow-public-import re-exports Slice s4 OuterDF phase codecs and 3-phase closers

/-!
# Closed Concrete `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` & Phase Closers for Slices `s3` & `s4` (`SessionTouchedSlices34`)

**Not trusted.** Re-export facade preserving all externally used public declarations of
`SessionTouchedSlices34` across `SessionTouchedSlices34Clamp`,
`SessionTouchedSlices34QueryCodes`, `SessionTouchedSlices34Fig8`, and
`SessionTouchedSlices34OuterDF` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34

export SessionTouchedSlices34Clamp (
  nw_desFOKNT_bs sLayPt_desFOKNT_clamp sLayPt_desFOKNT_fpSt65 sessTag_primOKC_at_cap_HT
  sessTag_primOKC_capNat65_HT)
export SessionTouchedSlices34Clamp (
  queryPrimOKN_post_bPost_HT mkSessQueryCodeOfChal_opCap_okOnHT mkSessQueryCodeAll_opCap_okOnHT)

export SessionTouchedSlices34QueryCodes (
  ckaSessExtCodeC_extOKCHaltOn_closed prngSessExtCodeC_extOKCHaltOn_closed
  fsSessExtCodeC_extOKCHaltOn_closed f8SessExtCodeC_extOKCHaltOn_closed
  dfSessExtCodeC_extOKCHaltOn_closed)
export SessionTouchedSlices34QueryCodes (
  f8SessAllExtCodeC_extOKCHaltOn_closed dfSessAllExtCodeC_extOKCHaltOn_closed)

export SessionTouchedSlices34Fig8 (
  sLayPt_desFOKNT_st65 SerNatOKPOutT fig8SmRSerCode_serNatOKPT_outBound phaseDesCode_desOKT
  phaseDesCode_bool_desOKT)
export SessionTouchedSlices34Fig8 (
  spk_assocSumVal_eq fig8SmCodecCode_step_desOKT65 fig8SmSer_unit_serNatOKPT
  fig8SmSer_bool_serNatOKPT shortAnsAt_le_sessWireAnsA)
export SessionTouchedSlices34Fig8 (
  inOK_of_len_le_34 desSerOK_nativeRC_init_34 desSerOKG_nativeRC_handle_34
  desSerOKG_nativeRC_finish_34 Fig8InitDesSpec)
export SessionTouchedSlices34Fig8 (
  fig8InitDesSpec_dynInUnit transducer_progs_eq_of_eq compOps_mono_34
  fig8Slice_phases_haltStep_of_ext dynFig8SmCodecCode_ccEq)

namespace SerNatOKPOutT
export SessionTouchedSlices34Fig8.SerNatOKPOutT (toSerNatOKP)
end SerNatOKPOutT

export SessionTouchedSlices34OuterDF (
  ndesLeftTag_blockTouched fig8SmDFCodecCode_step_desOKT65 boolPhaseDesOKT smRT_serNatOKPT
  smRT_serNatOKPT_zero)
export SessionTouchedSlices34OuterDF (outerDFSlice_phases_haltStep_of_ext dynFig8SmDFCodecCode_ccEq)

export SessionTouchedSlices (
  RAMPhaseRawHaltsAt ramPhaseRawHaltsAt_to_ramPhaseHaltsAt ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt
  ramPhaseRawHaltsAt_wireIso ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso)
export SessionTouchedSlices (
  ramPhaseRawHaltsAt_of_phaseOKG_wireIso nativeRC_phases_haltStep_of_raw_halts)

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34
