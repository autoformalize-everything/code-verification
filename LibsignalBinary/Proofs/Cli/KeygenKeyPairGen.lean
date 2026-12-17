/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Cli.Coins

/-!
# Verification of `libsignal_core::curve::KeyPair::generate::<Coins>` (`KeygenKeyPairGen`)

Establishes `AbiCallOk` for `keyPairGenerateCoinsAtom` (`32` instructions: `Coins::fill_bytes`
32 B, X25519 scalar clamping, `PrivateKey::derive_public_key_bytes`, and `StaticSecret::drop`).

Allocates the 96-byte stack frame, invokes `<Coins as RngCore>::fill_bytes(32)`, applies
`and 0xf8` / `bfxil 0x40` byte clamping in place, copies the clamped 32-byte scalar to
`[sp..sp+0x20)`, invokes `PrivateKey::derive_public_key_bytes` into `outPtr`, stores the clamped
private key at `outPtr + 0x20`, zeroizes via `StaticSecret::drop`, and frees the frame.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenKeyPairGen

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails SepProp SepPersistent
  ptsTo ptsToU8 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  pure_sepConj_intro_left sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.Ratchet (clampScalar)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  x25519PublicKeyFromSecretSpec
  x25519PublicKeyFromSecretSpec_frameX16 x25519PublicKeyFromSecretSpec_frameX30
  x25519Drop32CallSpec x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  KeyPairAt PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx derive_public_key_bytes_sym_ok
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx coinsDraw coinsDraw_fst_length
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  keyPairGenerateCoinsSym keyPairGenerateCoinsAtom
  KeygenCryptoPlacement KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx
  keyPairGenerateCoinsSpec keyPairFromTape
)

attribute [local simp]
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  x25519PublicKeyFromSecretSpec_frameX16 x25519PublicKeyFromSecretSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30

private theorem ptsTo_32_split_u128 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word128OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word128OfBytesLE bs 16)) := by
  have hdrop_len : (bs.drop 16).length ≤ 16 := by simp [hlen]
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le hdrop_len, List.take_append_drop]
  have h0 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h16 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  have hlen0 : ((bs.drop 0).take 16).length = 16 := by simp [hlen]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, hlen0, ← h0, ← h16] at happ
  exact happ

private theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have hd : (bs.drop 16).length ≤ 16 := by simp [hlen]
  rw [List.take_of_length_le hd, List.take_append_drop]

private theorem clamp_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧
      raw = [b0] ++ mid30 ++ [b31] ∧
      (clampScalar ⟨raw, h32⟩).toList =
        [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid30 : List (BitVec 8))
    (b31 : BitVec 8) (h30 : mid30.length = 30) :
    ptsTo p .full ([b0] ++ mid30 ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full b31) := by
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [h30])
  have s2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [h30])
  rw [show ([b0] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [h30, show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at s2
  rw [List.append_assoc, s1, s2]
  rfl

private theorem clamp_bfxil_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem clamp_and_f8_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) =
      b &&& 0xf8#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

/-- `keyPairGenerateCoinsAtom` satisfies `keyPairGenerateCoinsSpec`. -/
theorem keypair_generate_coins_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (_hpl : KeygenCryptoPlacement pl)
    (dqTape : Dfrac) (outPtr coinsPtr nextPtr : BitVec 64) (tape : List (BitVec 8))
    {stackNeed : Nat} (_hstack : 2048 ≤ stackNeed := by decide)
    (_hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr keyPairGenerateCoinsAtom.id) ctx
      (keyPairGenerateCoinsSpec pl dqTape outPtr coinsPtr nextPtr tape stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded keyPairGenerateCoinsAtom pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hctx_coins : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_c25519 : ctx ⊢ Curve25519LoadedCtx pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_extra : ctx ⊢ ProtocolExtraCtx pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hven2c : pl.veneerAt keyPairGenerateCoinsAtom.id 0x2c = none :=
    _hpl.ven_keypair_none (off := 0x2c) (by decide)
  have hven5c : pl.veneerAt keyPairGenerateCoinsAtom.id 0x5c = none :=
    _hpl.ven_keypair_none (off := 0x5c) (by decide)
  have hven6c : pl.veneerAt keyPairGenerateCoinsAtom.id 0x6c = none :=
    _hpl.ven_keypair_none (off := 0x6c) (by decide)
  have hc25519 := curve25519_holds _hpl.curve25519
  have hmont := hc25519.montgomery (onExit := onExit) hctx_c25519
  let raw : List (BitVec 8) := (coinsDraw tape 32).1
  have hraw32 : raw.length = 32 := coinsDraw_fst_length tape 32
  let clVec : List.Vector (BitVec 8) 32 := clampScalar ⟨raw, hraw32⟩
  let cl : List (BitVec 8) := clVec.toList
  have hcl32 : cl.length = 32 := clVec.toList_length
  refine AbiCallOk.conseq
    (spec := keyPairGenerateCoinsSpec pl dqTape outPtr coinsPtr nextPtr tape 2048)
    _hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [keyPairGenerateCoinsSpec]
  sym_open_inv as ⟨hx0, hx1, hout_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hsp ⊢
  subst x0 x1
  sym_stack_alloc 96
  stack_frame split (sp - 96#64) [32, 32, 16, 8, 8]
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub96 : (sp - 96#64).toNat = sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hsp0_bnd : (sp - 96#64).toNat + 32 ≤ 2 ^ 64 := by omega
  have hsp32_bnd : (sp - 96#64 + 32#64).toNat + 32 ≤ 2 ^ 64 := by
    have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
    rw [BitVec.toNat_add, hsub96, h32, Nat.mod_eq_of_lt (by omega)]; omega
  have hout0_bnd : outPtr.toNat + 32 ≤ 2 ^ 64 := by omega
  have hout32_bnd : (outPtr + 32#64).toNat + 32 ≤ 2 ^ 64 := by
    have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
    rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt (by omega)]; omega
  sym_block
  sep_rw [ptsTo_uninit_of_full (sp - 96#64 + 32#64) (Arm64.leBytes128 0#128 ++ Arm64.leBytes128 0#128)]
  have hfill := ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit) dqTape
    (sp - 96#64 + 32#64) nextPtr 32 tape _hpl.coins hctx_coins
  sym_call hfill
  rcases clamp_split32 hraw32 with ⟨b0, mid30, b31, hmid30, hraw_eq, hcl_eq⟩
  have hraw_pts : ptsTo (sp - 96#64 + 32#64) .full raw =
      (ptsToU8 (sp - 96#64 + 32#64) .full b0 ∗
       ptsTo (sp - 96#64 + 32#64 + 1#64) .full mid30 ∗
       ptsToU8 (sp - 96#64 + 32#64 + 31#64) .full b31) := by
    rw [hraw_eq, ptsTo_split_1_30_1 _ b0 mid30 b31 hmid30]
  rw [hraw_pts]
  sym_steps to 0x54
  rw [clamp_bfxil_u8 b31, clamp_and_f8_u8 b0]
  have hcl_pts :
      (ptsToU8 (sp - 96#64 + 32#64) .full (b0 &&& 0xf8#8) ∗
       ptsTo (sp - 96#64 + 32#64 + 1#64) .full mid30 ∗
       ptsToU8 (sp - 96#64 + 32#64 + 31#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) =
      ptsTo (sp - 96#64 + 32#64) .full cl := by
    dsimp only [cl, clVec]
    rw [hcl_eq, ptsTo_split_1_30_1 _ (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) hmid30]
  sep_rw [Entails.of_eq hcl_pts]
  rw [ptsTo_32_split_u128 (sp - 96#64 + 32#64) .full hcl32]
  sym_block
  rw [leBytes128_pair_of_len32 hcl32]
  sep_rw [Entails.of_eq (ptsTo_32_split_u128 (sp - 96#64 + 32#64) .full hcl32).symm]
  have hout_split : ptsToUninit outPtr 64 =
      (ptsToUninit outPtr 32 ∗ ptsToUninit (outPtr + 32#64) 32) :=
    ptsToUninit_add (addr := outPtr) (m := 32) (n := 32) (by decide)
  rw [hout_split]
  have hderive := derive_public_key_bytes_sym_ok
    (x25519PublicKeyFromSecretSpec outPtr (sp - 96#64) .full cl)
    (x25519PublicKeyFromSecretSpec_frameX16 outPtr (sp - 96#64) .full cl)
    _hpl.protoExtra hctx_extra
    (hmont.sym_x25519_pk_from_static_ok outPtr (sp - 96#64) .full cl)
  sym_call hderive
  rw [ptsTo_32_split_u128 (sp - 96#64) .full hcl32]
  sym_block
  rw [leBytes128_pair_of_len32 hcl32]
  sep_rw [Entails.of_eq (ptsTo_32_split_u128 (sp - 96#64) .full hcl32).symm]
  have hdrop := hc25519.x25519_static_drop_ok (onExit := onExit) 512 (sp - 96#64) cl hctx_c25519
  sym_call hdrop
  sep_rw [ptsTo_uninit_of_full (sp - 96#64 + 32#64) cl]
  rw [hcl32]
  have hkp :
      (ptsTo outPtr .full
          (VerifiedLibraries.Common.natToLeBytes 32
            (LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs.edToMontU
              (VerifiedLibraries.Common.edSmul
                (VerifiedLibraries.Common.clampScalar cl)
                VerifiedLibraries.Common.edBasepoint))) ∗
       ptsTo (outPtr + 32#64) .full cl) ⊢
      KeyPairAt outPtr .full (keyPairFromTape tape) := by
    have hpub :
        VerifiedLibraries.Common.natToLeBytes 32
          (LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs.edToMontU
            (VerifiedLibraries.Common.edSmul
              (VerifiedLibraries.Common.clampScalar cl)
              VerifiedLibraries.Common.edBasepoint)) =
        CryptoGames.RFC7748.x25519Pubkey cl :=
      (x25519Pubkey_eq_edBasepoint cl).symm
    rw [hpub]
    unfold KeyPairAt PublicKeyAt PrivateKeyAt keyPairFromTape
    exact pure_sepConj_intro_left hout_bnd
      (sepConj_mono
        (pure_sepConj_intro_left hout0_bnd Entails.rfl)
        (pure_sepConj_intro_left hout32_bnd Entails.rfl))
  sep_rw [hkp]
  sym_block
  stack_frame join (sp - 96#64)
  sym_stack_free
  sym_ret

/-- Symbol-addressed `KeyPair::generate::<Coins>` contract (`0-sorry` wrapper). -/
theorem keypair_generate_coins_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (dqTape : Dfrac) (outPtr coinsPtr nextPtr : BitVec 64) (tape : List (BitVec 8))
    {stackNeed : Nat} (hstack : 2048 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr keyPairGenerateCoinsSym) ctx
      (keyPairGenerateCoinsSpec pl dqTape outPtr coinsPtr nextPtr tape stackNeed) := by
  rw [hpl.sym_keypair_generate]
  exact keypair_generate_coins_atom_ok hpl dqTape outPtr coinsPtr nextPtr tape hstack hctx

end LibsignalBinary.Proofs.Cli.KeygenKeyPairGen
