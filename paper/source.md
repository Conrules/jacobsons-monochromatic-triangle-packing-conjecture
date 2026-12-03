# Paper verification files

The [paper](manuscript/jacobson.pdf) describes these scripts in its “Verification files” subsection and reproducibility appendix. The commands below use Python 3 and its standard library. Run them with assertions enabled.

## Verify the paper's computations

Run the full driver from this directory.

```sh
python verify_source.py
```

The [driver](verify_source.py) checks the recorded certificate hashes and runs the exact computations using the accompanying Python files and JSON witnesses. The manuscript can be rebuilt from `manuscript/` with `latexmk -pdf jacobson.tex`.

## Run individual certificate checks

Run the three principal checks from [第四轮/计算](第四轮/计算).

```sh
python verify_projected.py certificate_blend_repaired.json
python verify_conditional.py certificate_universal_variance_v2.json
python verify_conditional.py certificate_variance_station_001752.json
```

Run the density and light-pentagon checks from [第四轮/结构](第四轮/结构).

```sh
python verify_c5_density.py c5_density_first.json --require 32347/1000000
python verify_c5_polynomial.py c5_light_01_retry.json
```

The full driver also runs the [local envelope](第四轮/verify_local_envelope.py), [cycle allocation](第四轮/cyclic_allocation.py), [effective-support bounds](第四轮/结构/verify_effective_support.py), [degree-corrected anchor](第四轮/锚点/verify_degree_corrected_anchor.py), and [product-law verifier](工作/literature/round3/verify_product_constant.py).
