// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! ProofLib V4 IR representation, L2 raising passes, and AArch64 machine-code decoding /
//! placement evaluation for offline certificate synthesis.

pub mod arm64_decode;
pub mod arm64_synth;
pub mod concrete_synth;
pub mod cps_synth;
pub mod driver;
pub mod emit;
pub mod ir;
pub mod l2_raise;
pub mod musl_synth;
