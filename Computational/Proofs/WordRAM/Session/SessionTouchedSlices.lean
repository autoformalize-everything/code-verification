/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer  -- proof-setup: allow-public-import re-exports shared touched combinators and KSerIT serializers
public import Computational.Proofs.WordRAM.Session.SessRestRegimeTouchedS1  -- proof-setup: allow-public-import re-exports unified Slice s1 codecs, query closers, and banked specs
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import re-exports unified sessAllPrimCap primitive answer cap

/-!
# Closed Concrete `ExtOKCHaltOn` / `DesOKT` / `SerNatOKPT` & Phase Closers (`SessionTouchedSlices`)

**Not trusted.** Re-export facade preserving all active public declarations of
`SessionTouchedSlices` across `SessionTouchedSlicesKSer`, `SessRestRegimeTouchedS1`, and
`SessionAllPrimCap`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices

export SessionTouchedSlicesKSer (
  detBT_straightN detBT_loop_sum desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT)
export SessionTouchedSlicesKSer (KSerIT kserPrefixed_t kserProd_t kserOpt_t kserListInner_t)
export SessionTouchedSlicesKSer (
  kserListOuter_t kFlatSer_t RAMPhaseRawHaltsAt ramPhaseRawHaltsAt_to_ramPhaseHaltsAt
  ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt)
export SessionTouchedSlicesKSer (
  ramPhaseRawHaltsAt_wireIso ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso
  ramPhaseRawHaltsAt_of_phaseOKG_wireIso nativeRC_phases_haltStep_of_raw_halts)

namespace KSerIT
export SessionTouchedSlicesKSer.KSerIT (detBT liftLvl toNSerI_t)
end KSerIT

export SessRestRegimeTouchedS1 (
  spqrChainAddEpochDomSer_nserIT spkPureRest_cod_le_cap spkPureRestExtCodeC_extOKCHaltOn_uncond
  flatPtCodecCode_desOKT_of_fits flatPtCodecCode_serNatOKPT)
export SessRestRegimeTouchedS1 (
  sessGameCodecCode_desOKT_flat sessGameCodecCode_serNatOKPT_step sessGameCodecCode_serNatOKPT_flat
  sessGameCodecCode_desOKT_step_sharp sessGameCodecCode_serNatOKPT_step_zero)
export SessRestRegimeTouchedS1 (
  desSerOK_nativeRC_init desSerOKG_nativeRC_handle desSerOKG_nativeRC_finish spkSess_lay_ok_s1
  spkSess_tD_ge3_s1)
export SessRestRegimeTouchedS1 (
  spkSess_q_tD_le_s1 spkSess_bool_tD_le_s1 queriesIn_true_s1 smRBits_pair_encode
  spkSessRespCap_le_sessionGameAnsBound)
export SessRestRegimeTouchedS1 (
  dynPatchInitOnlyRed_size_le sessBankedPrimCap sessBankedPrimCap_le_opCap
  ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso)

export SessionAllPrimCap (
  sessAllPrimCap sessAllPrimCap_ge_1024 sessAllPrimCap_le_bankedCap sessAllPrimCap_le_opCap
  sessAllPrimCap_le_spkOpCapTight)
export SessionAllPrimCap (
  sessAllPrimCap_le_spkOpCap sessAllPrimCap_le_fsPrimAnsCap_of_fsCov
  shortAnsNonemptyAt_sessAllPrimCap sessPrimImpl_ans_bits_le_allCap)
end Computational.Proofs.WordRAM.Session.SessionTouchedSlices
