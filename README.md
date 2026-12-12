# prime-digit-dynamics

素数 p 的后继是 10p+(p mod 10) 的最大素因子。研究目标是证明所有素数被已知 26 周期吸引，或构造一个严格反例。当前总猜想仍待证明。

研究方法、RH/GRH 源码对照与阶段目标见 [方法复盘](METHOD_REVIEW.md)。从 [阶段状态](STATUS.md)、[命题台账](THEOREMS.md)、[证明义务](OBLIGATIONS.md) 和 [研究日志](RESEARCH_LOG.md) 开始。参考 Lean 源码的版本、依赖图及数学方法见 [研读记录](references/LEAN_READING.md)。本公开仓库按所有者选择保存代码、证书与研究台账；论文工作稿另行私有保管，早期遗失原件不再列为接续条件。

## 可复现检查

在项目根目录，Python 的独立证书校验不需要第三方库。SymPy 仅用于生成因子分解、分支表及短周期和多项式的独立交叉检查。

```sh
python experiments/verify.py
python experiments/contraction.py
python experiments/reciprocal_budget.py
python experiments/survival_windows.py
python experiments/record_products.py
python experiments/orbit_constraints.py
python experiments/boundary_words.py
python experiments/method_checks.py
python experiments/endpoint_losses.py
python experiments/two_block_descents.py
python experiments/centered_cuts.py
python experiments/block_obstructions.py
python experiments/sparse_cuts.py
sha256sum --check experiments/SHA256SUMS
python experiments/short_cycles.py
python experiments/constants.py
python -m pip install -r experiments/requirements.txt
python experiments/generate.py
python experiments/branches.py
python experiments/audit_cycles.py
python experiments/crosscheck_sparse.py
python experiments/trial_products.py
python experiments/export_lean.py
```

Lean 使用 lean-toolchain、lakefile.toml 和 lake-manifest.json 固定版本。安装对应版本后运行以下命令。若 Mathlib 的公共缓存不可访问，Lake 可以从已固定的源码构建。

```sh
lake build
lake env lean experiments/Audit.lean
```

## 有限证书

experiments/base.tsv.gz 和 million.tsv.gz 每行依次为素数、到周期的距离、末位扩展整数的有序素因子列（含重数），三列以制表符分隔。最大因子即后继。距离零的行逐边验证完整周期，其余行严格降一。校验器还检查所有种子覆盖、全部中间节点可达、因子乘积及素性，遇到坏行即失败。million.tsv.gz 包括起点超过百万的必要中间点。

短周期证明的理论依据、余因子词的完备性和两个独立复算见 [命题台账](THEOREMS.md) 及 [审计记录](AUDIT.md)。每个数据文件的 SHA-256 见 experiments/SHA256SUMS。boundary_words.py 还会从头检查长六步首降实例的 Lucas 证书，枚举混合段的六种早期约分素数，并正向重建模 13 的返回词计数。它把 JSON 输出到标准输出，可与保存的 boundary-words.json 逐字节对照。

method_checks.py 从完整图重放运行最小值与乘法阶界，枚举总指数至 4 的不同返回源类，并对 3660 个返回词列独立重放三份重复的普通整数提升。其标准输出可与 experiments/method-checks.json 逐字节对照。


endpoint_losses.py 从完整分解表复算端点高度与首次下降时长，用两种次序的整数枚举生成超额 7 在长度至少 96 时的间距证书。其输出应与 experiments/endpoint-losses.json 逐字节一致。

## 本地研究恢复包

从仓库根目录运行以下命令。第一条将当前公开提交与本地 paper/ 中的论文源码、PDF、恢复记录打成有版本的 ZIP，第二条逐文件复验。可通过重复的 --original 参数附带已有原件。没有原任务书时，清单如实记录缺项。遇到同名不同内容的恢复包会保留旧文件。

```sh
python tools/checkpoint.py ../checkpoint.zip --create .
python tools/checkpoint.py ../checkpoint.zip
```

仅含公开源码的 GitHub 下载包与包含论文的研究恢复包是两份交付。后者包含 CHECKPOINT.json、CHECKSUMS.json、paper/main.tex 和 paper/main.pdf。

## 逐切点核验

执行 `python experiments/centered_cuts.py`，标准输出应与 [centered-cuts.json](experiments/centered-cuts.json) 完全一致。程序用同一个完整因子表正向计算前缀积、反向计算后缀截距，逐步和按块核验 T25 的整数恒等式，复算 T26–T27 的幂整除和 C10 的周期首项下界。有限样本的十进分母逐段选择。关于一条假想无限轨道的统一阈值见[台账](THEOREMS.md)。

## 三块方程和任意多块的核验

执行 python experiments/block_obstructions.py 复算三块等式、末位表及移位高度，标准输出应与 [block-obstructions.json](experiments/block-obstructions.json) 相同。python experiments/sparse_cuts.py 独立使用整数消元计算行列式，检验前缀整除、进位组、可分解的反例与变精度的指数预算，结果见 [sparse-cuts.json](experiments/sparse-cuts.json)。两个程序只使用 Python 标准库和现有证书。T33 的无限序列结论依赖手工证明，运行这些程序不会验证该结论的全部量词。
