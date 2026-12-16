/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRetBridge -- proof-setup: allow-public-import
meta import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
meta import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid bobUuid serializeAddresses)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (S0Comp myGhostComp)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs (NodeSkel)

@[expose] def cliAddrOf (id : Nat) : HwBytes :=
  if id == 142 || id == 158 then serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ else []

open Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
  (b00 b01 b02 b03 b05 b08 bU32_0 bU32_1 bU32_2 bZ32 bFF32 bAlice bBob bPqxdhInfo bRatchetInfo
   bMsgKeysInfo)

private meta def cliSkels : List NodeSkel := [
  .lit b01, .lit b00, .lit bAlice, .lit bBob, .lit b05, .rnd 0 32,
  .dhPk 5, .cat 4 6, .rnd 5 32, .dhPk 8, .cat 4 9, .lit bZ32,
  .lit bFF32, .rnd 10 32, .dhPk 13, .dh 14 5, .rnd 22 32, .dhPk 16,
  .dh 17 8, .dh 17 13, .rnd 16 64, .kemPk 20, .rnd 23 32,
  .kemSS 21 22, .cat 19 23, .cat 18 24, .cat 15 25, .cat 12 26,
  .kdf 11 27, .lit bPqxdhInfo, .cat 29 0, .kdf 28 30, .rnd 24 32,
  .dhPk 32, .dh 33 13, .kdf 31 34, .lit bRatchetInfo, .cat 36 0,
  .kdf 35 37, .lit b02, .cat 36 39, .cat 38 40, .kdf 35 41,
  .lit bU32_0, .cat 33 31, .cat 29 39, .cat 31 45, .kdf 28 46,
  .lit b03, .cat 29 48, .cat 47 49, .kdf 28 50, .sInit 51 1,
  .lit [], .cat 1 53, .cat 0 54, .cat 43 55, .kdf 42 39,
  .lit bU32_1, .rnd 32 32, .sSendSt 52 59, .kdf 57 39, .lit bU32_2,
  .rnd 39 32, .sSendSt 60 63, .rnd 45 32, .dhPk 65, .dh 66 32,
  .kdf 38 67, .kdf 68 37, .cat 69 40, .kdf 68 70, .sInit 51 0,
  .sSendM 52 59, .sRecvSt 72 73, .cat 0 55, .cat 58 75,
  .sSendM 60 63, .sRecvSt 74 77, .cat 62 75, .kdf 71 39, .rnd 59 32,
  .sSendSt 78 81, .rnd 65 32, .dhPk 83, .dh 84 65, .kdf 69 85,
  .kdf 86 37, .cat 87 40, .kdf 86 88, .sSendM 78 81, .sRecvSt 64 90,
  .cat 0 75, .cat 58 92, .kdf 89 39, .rnd 77 32, .sSendSt 91 95,
  .cat 1 5, .cat 1 97, .cat 2 98, .cat 1 99, .cat 0 100, .cat 0 101,
  .cat 0 102, .cat 0 103, .cat 0 104, .cat 1 8, .cat 1 106,
  .cat 3 107, .cat 1 108, .cat 0 109, .cat 0 110, .cat 0 111,
  .cat 0 13, .cat 1 113, .cat 3 114, .cat 1 115, .cat 0 116,
  .cat 0 117, .cat 0 118, .cat 1 20, .cat 0 120, .cat 3 121,
  .cat 1 122, .cat 0 123, .cat 0 124, .cat 0 125, .kemEnc 21 22,
  .sChain 51 1 58, .kdf 42 0, .kdf 128 129, .lit bMsgKeysInfo,
  .cat 131 0, .kdf 130 132, .cat 131 39, .cat 133 134, .kdf 130 135,
  .cat 131 48, .cat 136 137, .kdf 130 138, .rnd 31 32,
  .sym 133 139 140,
  .trW 4 33 0 0 141 73 (DY.TrWire.canonicalVariation), .cat 10 142,
  .cat 7 143, .kdf 136 144, .tr8 145, .cat 142 146, .sSendK 60 63,
  .kdf 57 0, .kdf 148 149, .kdf 150 132, .cat 151 134, .kdf 150 152,
  .cat 153 137, .kdf 150 154, .rnd 38 32, .sym 151 155 156,
  .trW 4 33 1 0 157 77 (DY.TrWire.canonicalVariation), .cat 10 158,
  .cat 7 159, .kdf 153 160, .tr8 161, .cat 158 162, .sSendK 78 81,
  .kdf 71 0, .kdf 164 165, .kdf 166 132, .cat 167 134, .kdf 166 168,
  .cat 169 137, .kdf 166 170, .rnd 58 32, .sym 167 171 172,
  .trW 4 66 0 0 173 90 (DY.TrWire.canonicalVariation), .cat 7 174,
  .cat 10 175, .kdf 169 176, .tr8 177, .cat 174 178, .sSendK 91 95,
  .kdf 89 0, .kdf 180 181, .kdf 182 132, .cat 183 134, .kdf 182 184,
  .cat 185 137, .kdf 182 186, .rnd 76 32, .sym 183 187 188,
  .sSendM 91 95,
  .trW 4 84 0 1 189 190 (DY.TrWire.canonicalVariation), .cat 10 191,
  .cat 7 192, .kdf 185 193, .tr8 194, .cat 191 195, .rnd 11 64,
  .cat 4 14, .sig 8 197 198, .rnd 17 64, .lit b08, .cat 201 21,
  .sig 8 200 202, .rnd 83 32, .kdf 11 129, .kdf 205 132,
  .cat 206 134, .kdf 205 207, .cat 208 137, .kdf 205 209,
  .kdf 208 144, .tr8 211, .kdf 148 129, .kdf 213 132, .cat 214 134,
  .kdf 213 215, .cat 216 137, .kdf 213 217, .kdf 216 144, .tr8 219,
  .kdf 11 149, .kdf 221 132, .cat 222 134, .kdf 221 223,
  .cat 224 137, .kdf 221 225, .kdf 224 160, .tr8 227, .kdf 128 149,
  .kdf 229 132, .cat 230 134, .kdf 229 231, .cat 232 137,
  .kdf 229 233, .kdf 232 160, .tr8 235, .sChain 51 1 62,
  .kdf 237 149, .kdf 238 132, .cat 239 134, .kdf 238 240,
  .cat 241 137, .kdf 238 242, .kdf 241 160, .tr8 244, .dh 33 32,
  .kdf 38 246, .kdf 247 37, .cat 248 40, .kdf 247 249, .kdf 250 39,
  .kdf 251 39, .kdf 250 0, .kdf 251 0, .kdf 11 254, .kdf 255 132,
  .cat 256 134, .kdf 255 257, .cat 258 137, .kdf 255 259,
  .cat 7 158, .cat 10 261, .kdf 258 262, .tr8 263, .kdf 128 254,
  .kdf 265 132, .cat 266 134, .kdf 265 267, .cat 268 137,
  .kdf 265 269, .kdf 268 262, .tr8 271, .kdf 148 254, .kdf 273 132,
  .cat 274 134, .kdf 273 275, .cat 276 137, .kdf 273 277,
  .kdf 276 262, .tr8 279, .sRecvK 52 77, .kdf 281 254, .kdf 282 132,
  .cat 283 134, .kdf 282 284, .cat 285 137, .kdf 282 286,
  .kdf 285 262, .tr8 288, .sRecvK 60 77, .kdf 290 254, .kdf 291 132,
  .cat 292 134, .kdf 291 293, .cat 294 137, .kdf 291 295,
  .kdf 294 262, .tr8 297, .sRecvK 64 77, .kdf 299 254, .kdf 300 132,
  .cat 301 134, .kdf 300 302, .cat 303 137, .kdf 300 304,
  .kdf 303 262, .tr8 306, .sRecvK 74 77, .kdf 308 149, .kdf 309 132,
  .cat 310 134, .kdf 309 311, .cat 312 137, .kdf 309 313,
  .kdf 312 160, .tr8 315, .kdf 11 165, .kdf 317 132, .cat 318 134,
  .kdf 317 319, .cat 320 137, .kdf 317 321, .kdf 320 176, .tr8 323,
  .kdf 128 165, .kdf 325 132, .cat 326 134, .kdf 325 327,
  .cat 328 137, .kdf 325 329, .kdf 328 176, .tr8 331, .kdf 148 165,
  .kdf 333 132, .cat 334 134, .kdf 333 335, .cat 336 137,
  .kdf 333 337, .kdf 336 176, .tr8 339, .dh 66 65, .kdf 69 341,
  .kdf 342 37, .cat 343 40, .kdf 342 344, .kdf 345 39, .kdf 345 0,
  .kdf 11 347, .kdf 348 132, .cat 349 134, .kdf 348 350,
  .cat 351 137, .kdf 348 352, .cat 10 174, .cat 7 354, .kdf 351 355,
  .tr8 356, .kdf 128 347, .kdf 358 132, .cat 359 134, .kdf 358 360,
  .cat 361 137, .kdf 358 362, .kdf 361 355, .tr8 364, .kdf 148 347,
  .kdf 366 132, .cat 367 134, .kdf 366 368, .cat 369 137,
  .kdf 366 370, .kdf 369 355, .tr8 372, .kdf 164 347, .kdf 374 132,
  .cat 375 134, .kdf 374 376, .cat 377 137, .kdf 374 378,
  .kdf 377 355, .tr8 380, .sRecvK 52 90, .kdf 382 165, .kdf 383 132,
  .cat 384 134, .kdf 383 385, .cat 386 137, .kdf 383 387,
  .kdf 386 176, .tr8 389, .sRecvK 60 90, .kdf 391 165, .kdf 392 132,
  .cat 393 134, .kdf 392 394, .cat 395 137, .kdf 392 396,
  .kdf 395 176, .tr8 398, .sRecvK 64 90, .kdf 400 165, .kdf 401 132,
  .cat 402 134, .kdf 401 403, .cat 404 137, .kdf 401 405,
  .kdf 404 176, .tr8 407, .sRecvK 74 90, .kdf 409 347, .kdf 410 132,
  .cat 411 134, .kdf 410 412, .cat 413 137, .kdf 410 414,
  .kdf 413 355, .tr8 416, .sRecvK 78 90, .kdf 418 347, .kdf 419 132,
  .cat 420 134, .kdf 419 421, .cat 422 137, .kdf 419 423,
  .kdf 422 355, .tr8 425, .sRecvK 82 90, .kdf 427 347, .kdf 428 132,
  .cat 429 134, .kdf 428 430, .cat 431 137, .kdf 428 432,
  .kdf 431 355, .tr8 434, .dh 84 32, .kdf 38 436, .kdf 437 37,
  .cat 438 40, .kdf 437 439, .kdf 440 39, .kdf 440 0, .kdf 11 442,
  .kdf 443 132, .cat 444 134, .kdf 443 445, .cat 446 137,
  .kdf 443 447, .cat 7 191, .cat 10 449, .kdf 446 450, .tr8 451,
  .kdf 128 442, .kdf 453 132, .cat 454 134, .kdf 453 455,
  .cat 456 137, .kdf 453 457, .kdf 456 450, .tr8 459, .kdf 148 442,
  .kdf 461 132, .cat 462 134, .kdf 461 463, .cat 464 137,
  .kdf 461 465, .kdf 464 450, .tr8 467, .kdf 164 442, .kdf 469 132,
  .cat 470 134, .kdf 469 471, .cat 472 137, .kdf 469 473,
  .kdf 472 450, .tr8 475, .kdf 180 442, .kdf 477 132, .cat 478 134,
  .kdf 477 479, .cat 480 137, .kdf 477 481, .kdf 480 450, .tr8 483,
  .kdf 11 181, .kdf 485 132, .cat 486 134, .kdf 485 487,
  .cat 488 137, .kdf 485 489, .kdf 488 193, .tr8 491, .kdf 128 181,
  .kdf 493 132, .cat 494 134, .kdf 493 495, .cat 496 137,
  .kdf 493 497, .kdf 496 193, .tr8 499, .kdf 148 181, .kdf 501 132,
  .cat 502 134, .kdf 501 503, .cat 504 137, .kdf 501 505,
  .kdf 504 193, .tr8 507, .kdf 164 181, .kdf 509 132, .cat 510 134,
  .kdf 509 511, .cat 512 137, .kdf 509 513, .kdf 512 193, .tr8 515,
  .dh 84 83, .kdf 87 517, .kdf 518 37, .cat 519 40, .kdf 518 520,
  .kdf 521 39, .kdf 521 0, .kdf 11 523, .kdf 524 132, .cat 525 134,
  .kdf 524 526, .cat 527 137, .kdf 524 528, .kdf 527 450, .tr8 530,
  .kdf 128 523, .kdf 532 132, .cat 533 134, .kdf 532 534,
  .cat 535 137, .kdf 532 536, .kdf 535 450, .tr8 538, .kdf 148 523,
  .kdf 540 132, .cat 541 134, .kdf 540 542, .cat 543 137,
  .kdf 540 544, .kdf 543 450, .tr8 546, .kdf 164 523, .kdf 548 132,
  .cat 549 134, .kdf 548 550, .cat 551 137, .kdf 548 552,
  .kdf 551 450, .tr8 554, .kdf 180 523, .kdf 556 132, .cat 557 134,
  .kdf 556 558, .cat 559 137, .kdf 556 560, .kdf 559 450, .tr8 562,
  .sRecvK 52 190, .kdf 564 442, .kdf 565 132, .cat 566 134,
  .kdf 565 567, .cat 568 137, .kdf 565 569, .kdf 568 450, .tr8 571,
  .sRecvK 60 190, .kdf 573 442, .kdf 574 132, .cat 575 134,
  .kdf 574 576, .cat 577 137, .kdf 574 578, .kdf 577 450, .tr8 580,
  .sRecvK 64 190, .kdf 582 442, .kdf 583 132, .cat 584 134,
  .kdf 583 585, .cat 586 137, .kdf 583 587, .kdf 586 450, .tr8 589,
  .sRecvK 91 190, .kdf 591 442, .kdf 592 132, .cat 593 134,
  .kdf 592 594, .cat 595 137, .kdf 592 596, .kdf 595 450, .tr8 598,
  .sRecvK 96 190, .kdf 600 442, .kdf 601 132, .cat 602 134,
  .kdf 601 603, .cat 604 137, .kdf 601 605, .kdf 604 450, .tr8 607,
  .sRecvK 74 190, .kdf 609 181, .kdf 610 132, .cat 611 134,
  .kdf 610 612, .cat 613 137, .kdf 610 614, .kdf 613 193, .tr8 616,
  .sRecvK 78 190, .kdf 618 181, .kdf 619 132, .cat 620 134,
  .kdf 619 621, .cat 622 137, .kdf 619 623, .kdf 622 193, .tr8 625,
  .sRecvK 82 190, .kdf 627 181, .kdf 628 132, .cat 629 134,
  .kdf 628 630, .cat 631 137, .kdf 628 632, .kdf 631 193, .tr8 634,
  .kdf 564 523, .kdf 636 132, .cat 637 134, .kdf 636 638,
  .cat 639 137, .kdf 636 640, .kdf 639 450, .tr8 642, .kdf 573 523,
  .kdf 644 132, .cat 645 134, .kdf 644 646, .cat 647 137,
  .kdf 644 648, .kdf 647 450, .tr8 650, .kdf 582 523, .kdf 652 132,
  .cat 653 134, .kdf 652 654, .cat 655 137, .kdf 652 656,
  .kdf 655 450, .tr8 658, .kdf 591 523, .kdf 660 132, .cat 661 134,
  .kdf 660 662, .cat 663 137, .kdf 660 664, .kdf 663 450, .tr8 666,
  .kdf 600 523, .kdf 668 132, .cat 669 134, .kdf 668 670,
  .cat 671 137, .kdf 668 672, .kdf 671 450, .tr8 674
]

run_cmd
  Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.emitCertTable "cli"
    10 9 4 myInterp S0Comp myGhostComp cliSkels

end Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs
