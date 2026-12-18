# The `afe` branch

This is autoformalize-everything's fork of
[google-deepmind/code-verification](https://github.com/google-deepmind/code-verification). Branch
`afe` starts at upstream's `d0650dd` (2026-12-17). It holds engine work that the bzip2
verification trial's `prooflib` track needs
([autoformalize-everything/afe-oss](https://github.com/autoformalize-everything/afe-oss),
`projects/bzip2/prooflib`), written so that it can go upstream. Everything outside `afe/` is the
engine and follows upstream's conventions (`CONTRIBUTING.md`, the READMEs and `AGENT_MEMORY.md`
files, the trusted/untrusted split). `afe/` is ours and is not meant to go upstream.

## The bzip2 fixture (`afe/bzip2`)

The track's inputs and outputs, so that engine changes can be checked against real code without
the track:

- `Bzip2ProofLib/Atoms/*`: the AArch64 code of libbz2 1.0.8's seven objects (clang 22.1.8), as
  `elf2lean` extracts it, copied from the track at the commit in `SOURCE`.
- `fn/<f>/decompile.toml`: the track's `arm64-decompile` configuration for each function.
- `fn/<f>/Decomp.lean` (and `Decomp/` shards): the blocks `arm64-decompile --v2` lifts, with the
  certificate the Lean kernel checks (`checkFnDecompiled`).
- `lakefile.lean`: a Lake package that requires this checkout's `prooflib-arm64` and builds all of
  them.

## Checking

`afe/check.sh [F...]` builds `arm64-decompile` from this checkout, regenerates every function's
blocks and compares them with the committed ones (`afe/bzip2/regen.py`; `--update` writes them),
and builds the fixture, which kernel-checks every certificate. In the `afe-bzip2-prooflib` image
(afe-oss `images/bzip2-prooflib`), `afe/seed.sh` first copies the image's prebuilt engine at the
base commit, so only what a change touches is rebuilt.

## Changes from upstream

| Change | Status |
|---|---|
| (none yet) | |
