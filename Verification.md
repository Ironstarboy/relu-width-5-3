# Verification

## Certificate replay

The [v1.0.0 bundle](https://github.com/Ironstarboy/relu-width-5-3/releases/download/v1.0.0/ReLU53-verified.zip) contains both source and certificate. It does not include the Lean compiler. Run the following in the extracted `ReLU53` directory with Python 3.10 or later and the [pinned Lean version](lean-toolchain) installed.

```sh
python3 verify.py --both
```

The script checks file hashes, the certificate digest, 11 theorem names and the three axiom names. It then runs `leanchecker` and `leanchecker-paranoid` on the whole exported dependency closure, starting in empty kernel environments. These are two builds of the same version of Lean. The script uses only the Python standard library, runs on demand and needs about 1 GB of temporary disk space. The tested platform is Linux x86-64.

A plain source checkout omits the large certificate. To add it before the same check, run

```sh
curl -fL https://github.com/Ironstarboy/relu-width-5-3/releases/download/v1.0.0/Width53.ndjson.xz \
  -o certificate/Width53.ndjson.xz
```

`python3 verify.py --prefix /path/to/lean-installation` selects a toolchain containing `bin/`. The default runs only the standard build. `--inventory-only` skips the kernel and checks files and declarations only.

## Rebuild and export

With elan and Git available, use the pinned package manifest and run

```sh
lake exe cache get
lake build +Width53:olean
lake env lean --trust=0 -j4 Width53.lean
lake env lean --trust=0 -j4 Companion.lean
```

This downloads Mathlib and its pinned dependencies. The two topology libraries are included as selected sources. The original build used locally cached sources of the same pinned Mathlib packages. The proof does not import the upstream placeholder theorem.

To export the theorem closure again and replay the resulting file, run

```sh
bin="$(lean --print-prefix)/bin"
lake env "$bin/leanexport" Width53 -- Width53.uniform_gap OMA.S_g_relu_minimal_width_5_3.main OMA.solution Width53.Upper.width_eight Width53.sharp Width53.minimum_width Width53.Explicit.normalized_gap Width53.Explicit.polynomial_gap Width53.Explicit.real_formula_gap Width53.Explicit.unit_cube_gap Width53.Explicit.unit_cube_step > rebuilt.ndjson
"$bin/leanchecker" --from-export rebuilt.ndjson
```

The recorded [source check and export log](evidence/integrated.log) contains the axiom reports and kernel results. [Companion checks](evidence/companion.log) also certify the two hypotheses of the separate reduction. Kernel acceptance checks formal derivability. Matching a theorem to the intended approximation problem requires inspecting its statement and definitions.

## Digests for this release

* `Width53.lean`, 2,736 lines, SHA-256 `3a6e22343031e93a162dfbb8b766c3b0b3a75008bbbcf239a82653396c3a3e78`.
* `certificate/Width53.ndjson.xz`, 81,128,900 bytes, SHA-256 `b33ca5e8adf0453b94cc733dad8d06698bbe7c2a7d36abdbd753e70ef66d5eb6`.
* Uncompressed certificate, 882,473,991 bytes, SHA-256 `6f11e61b8f5c2c2655281c1523e5fa993b729a760db7b119486103cb192df167`.

The pinned toolchain is Lean 4.38.0-rc2 (11,312 stars at the time of publication). Earlier Lean versions can differ in kernel declarations, including the universe of `Quot`. Left to Solve's 4.33.1 submission checker cannot import the full set of dependencies here.
