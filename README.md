# CursorDelivery —— 可取消的序列读取与游标核验（Lean 4）

用 Lean 4 交付的**零外部依赖、可离线构建、带机器证明**的双读者序列读取系统。
两个读者拥有各自独立的游标；一方取消、一次读取没有数据（或事件已被保留窗口
淘汰）时，另一方的游标不会前移，行为方自己的游标也只有在一次读取**成功交付**
时才前进一格。重启后可以判定持久化游标是否仍落在保留区间 `[base, total]` 内，
并恢复读取语义。证明覆盖**任意动作交错**：有效游标读到的事件严格按原始追加
顺序排列，下标连续、无缺口、无重复。执行端缓存永远只保留最新 **256** 项，
处理 1,000,000 个事件后缓存大小恰为 256，与事件总量无关。

- 工具链：`leanprover/lean4:4.19.0`（见 `lean-toolchain`），仅使用 Lean 核心库
- 依赖：`lake-manifest.json` 中 `packages: []`，完全离线可构建
- 证明状态：全部模块 `lake build` 通过；源码中无 `sorry` / `admit` / `axiom` / `unsafe`
- 可执行验收：`cursor_delivery` 共 **46 项检查全部 PASS**，进程退出码 0

---

## 1. 需求与交付对照

| 原始要求 | 交付内容 | 证据 |
| --- | --- | --- |
| 两个读者进度不同、游标互不推动 | `System { log, a, b }` 与五个动作；`step` 逐点更新；`Core` 的 frame 引理 | `CursorDelivery/Core.lean:584`（`step_readA_preserves_b` 等 6 条 `rfl` 引理）；验收第 2 节逐刻位置轨迹 |
| 一方取消或一次读取无数据时，**另一方**游标不能前移 | 取消/空读/淘汰/越界四类非交付结果均不改变游标；跨读者 frame | `readView_nonDelivered_pos` (`Core.lean:445`)、`step_cancelA_pos` (`Core.lean:599`)；定理 `Refine.arbitrary_interleaving_cursor_isolation` (`CursorDelivery/Refine.lean:361`)；200k 步逐动作隔离检查 |
| 行为方自己的位置也只在成功交付时前进 | 读状态机 `readView`；交付逆像引理给出 `c' = { c with pos := c.pos + 1 }` | `readView_delivered_inv` (`Core.lean:357`)；头条定理的位置等式 `pos = 初始pos + 自身交付数` |
| 重开后判定位置是否还在保留区间 | `Snapshot` 快照、`restore`/`restore?`、区间判定定理、文本编解码与真实文件往返 | `reopen_withinRetention_iff` (`CursorDelivery/Reopen.lean:141`)、`restore_read_eq_snapshot_view` (`Reopen.lean:168`)、`restore?_snapshotOf` (`Reopen.lean:179`)；验收第 3 节写 `/tmp/cursor-delivery-snapshot.txt` 并读回 |
| 任意交错下有效游标读到原始顺序 | 抽象模型不变量 + 任意脚本归纳 + 具体系统精化传递 | `Spec.specScript_order` (`CursorDelivery/Spec.lean:355`)、`Refine.runScript_refines` (`Refine.lean:281`)、`arbitrary_interleaving_reads_original_order` (`Refine.lean:319`) |
| 执行端只留最近 256 项，百万事件不扩大缓存 | `Window.size_le : values.size ≤ cap` 结构不变量；满窗先删最旧再压入；百万实例定理 | `Window.push_size` (`Core.lean:75`)、`million_events_cache_is_256` (`Core.lean:744`)；验收第 1 节实测 1,000,000 次追加后 `size = 256`、过程中最大 256、耗时约 0.6 s |
| 完全离线、零外部依赖 | 只 `import` 本项目模块与 Lean 核心 | `lake-manifest.json`（`packages: []`）；`scripts/verify.sh` |

---

## 2. 构建与运行

```bash
# 方式一：一键脚本（构建 + 运行全部验收）
./scripts/verify.sh

# 方式二：手动
lake build
lake exe cursor_delivery
# 或直接运行产物
.lake/build/bin/cursor_delivery
```

`main : IO UInt32`：全部检查通过输出 `ALL CHECKS PASSED` 并返回 `0`；
任一检查失败则打印 `[FAIL]`、末尾 `N CHECK(S) FAILED` 并返回 `1`。

本次环境（Linux x86_64，Lean 4.19.0）的实测输出摘要：

```
== [1] Million-event bounded cache ==
  timing: 597 ms for 1,000,000 appends; max window size = 256
  [PASS] max window size across all 1,000,000 appends is 256
  [PASS] final window size is exactly 256
  [PASS] total counter is 1,000,000
  [PASS] retention base is 999,744
  [PASS] window equals history.drop 999744
  [PASS] window endpoints are 999744 and 999999
  [PASS] verified appendN path also yields size 256
...
== [4] LCG stress: 200,000 random interleaved actions ==
  generated 200000 actions / 60318 appends in 0 ms
  direct step-run: 53 ms; delivered A=60314, B=15336; final cache size=256
  [PASS] A delivered list is the oracle prefix of its delivery count
  [PASS] B delivered list is the oracle prefix of its delivery count
  [PASS] per-action cursor isolation holds over all 200,000 stress steps
  [PASS] runScript audit trace on 5,000 prefix agrees with direct step fold

ALL CHECKS PASSED        # 46 [PASS], 0 [FAIL], exit 0
```

压测中的两个读者恰好呈现“进度不同”的典型形态：读者 A 读得快，交付
60,314 / 60,318 个事件（始终在保留窗口内，仅差末尾 4 个未读）；读者 B 调度
较慢，连续交付前 15,336 个事件后游标跌破 `base` 被永久判定为 `evicted`，
之后 18 万余步不再移动。两者的交付列表都严格等于追加 oracle 的对应前缀。

> 计时为容器内单次观测，机器不同会有差异；缓存大小与所有断言是确定性的。

---

## 3. 索引约定与读状态机

- 事件按追加顺序编号：第 `i` 个追加的事件绝对下标为 `i`；`Log.total` 是
  累计追加数（单调）。
- 执行端 `Window` 是一个 `Array`，**最旧在前**，携带证明
  `size_le : values.size ≤ cap`；`cap = RETENTION_CAP = 256`。
- 保留区间：

  ```
  base = total - window.values.size = total - min total 256
  ```

  窗口内容逻辑上等于完整历史的 `List.drop base`，即最新的至多 256 个事件。
- 游标 `Cursor { pos : Nat, cancelled : Bool }`：`pos` 是下一个要读的绝对
  下标，初始为 0。
- 每次读的五种结果（`ReadResult`）：

  | 结果 | 触发条件 | 游标变化 |
  | --- | --- | --- |
  | `.delivered x c'` | 未取消、`base ≤ pos < total`、窗口查到 `x` | `pos := pos + 1`（唯一前进的情况） |
  | `.noData c` | `pos = total`（已追到末尾） | 不变 |
  | `.cancelled c` | `cancelled = true` | 不变 |
  | `.evicted c` | `pos < base`（事件已被淘汰；或活区间内查找缺失的防御分支） | 不变 |
  | `.ahead c` | `pos > total`（正常转移不可达，用于核验任意持久化值） | 不变 |

`Cursor.withinRetention` 是可执行的重开核验：`true ↔ base ≤ pos ∧ pos ≤ total`
（`Cursor.withinRetention_iff`，`Core.lean:688`）。

系统动作共五种：`.append x`、`.readA`、`.readB`、`.cancelA`、`.cancelB`。
`step` 的更新是**逐点（pointwise）**的：针对 A 的动作只替换 `System.a`
（追加只替换 `System.log`），B 的字段在定义上就是同一个项；反之亦然。
取消是粘性的——本模型中没有“取消后恢复”动作，符合“可取消读取”的语义。

---

## 4. 形式化证明架构

四个模块构成“可执行实现 ↔ 抽象模型 ↔ 精化传递 ↔ 持久化恢复”的完整链路：

### `CursorDelivery/Core.lean`（约 750 行，可执行 + 核心引理）

- 全部运行时定义：`Window`/`Log`（滑动窗口与不变量）、`statusOf` 三态判定及
  正反演引理、`readView` 共享状态机及其交付逆像/非交付位置/同余引理、
  `System`/`Action`/`StepOut`/`step`/`TraceAcc`/`runScript`。
- 隔离的操作层证据：6 条 frame `rfl` 引理、`step_cancelA_pos`、
  `read_noData_pos`、`read_cancelled_pos`、`read_evicted_pos`、
  `read_delivered_result`。
- 缓存界：`appendN_window_size`、`appendN_empty_size`、
  `million_events_cache_is_256`（`Core.lean:744`，结论
  `(appendN (Log.empty Nat 256) (List.range 1000000) CAP_POS).window.values.size = 256`）。

### `CursorDelivery/Spec.lean`（约 370 行，任意交错的抽象证明）

- `SpecSys { hist : List α; a b : Cursor }` 持有**完整追加历史**；
  `view σ` 把它投影成同一个 `ReadView`
  （`total = hist.length`、`base = length - min length cap`、`get? p = hist[p]?`）。
- `specStep`/`specAdvance`/`specScript` 与 Core 的 `step`/`advanceTrace`/
  `runScript` 形状一一对应。
- `ReaderGood hist c0 c del`：`c.pos = c0.pos + del.length` 且
  `∀ i < del.length, del[i]? = hist[c0.pos + i]?`——即交付序列是从初始位置
  开始的连续原始下标段。
- `specAdvance_preserves_good` 对全部 5 类动作 × 全部读结果逐一保持不变量；
  `specScript_good` 对任意动作表归纳；`specScript_order` 给出两个读者各自的
  位置等式与逐下标映射（右嵌套四元组）。

### `CursorDelivery/Refine.lean`（约 370 行，精化与头条定理）

- `LogRefines cap l h`：`l.total = h.length` 且
  `l.window.toList = h.drop l.base`——有界窗口正是完整历史的保留后缀；
  `LogRefines.append_refines` 证明每次追加（未满增长 / 满窗淘汰两分支）都保持
  该关系；`eventAt?_eq`/`read_eq` 证明活区间内查找与读结果一致。
- `SysRefines` 增加 `s.a = σ.a ∧ s.b = σ.b`；`step_refines` 证明每个动作
  的可观测输出相同且关系保持；`runScript_refines` 提升到任意脚本。
- **头条定理** `arbitrary_interleaving_reads_original_order`
  （`Refine.lean:319`）对任意初始相关状态与任意动作表给出六段结论：

  ```lean
  (runScript s0 acts hcap).deliveredA = (specScript σ0 acts).deliveredA ∧
  (runScript s0 acts hcap).deliveredB = (specScript σ0 acts).deliveredB ∧
  (runScript s0 acts hcap).sys.a.pos = s0.a.pos + (runScript ...).deliveredA.length ∧
  (∀ i, i < deliveredA.length →
      deliveredA[i]? = (specScript σ0 acts).sys.hist[s0.a.pos + i]?) ∧
  (runScript ...).sys.b.pos = s0.b.pos + deliveredB.length ∧
  (∀ i, i < deliveredB.length →
      deliveredB[i]? = (specScript σ0 acts).sys.hist[s0.b.pos + i]?)
  ```

  前两个等式把具体执行的交付列表绑定到抽象模型；位置等式正是游标隔离；
  两个全称映射就是“任意交错下按原始顺序连续读取、无缺口无重复”。
  `arbitrary_interleaving_cursor_isolation`（`Refine.lean:361`）是其位置
  推论的独立陈述。`Main.lean` 顶部还用编译期 `example` 把确定性验收脚本
  `demoActs` 与百万定理直接实例化到这些定理上。

### `CursorDelivery/Reopen.lean`（约 260 行，持久化与重开核验）

- `Snapshot α`：`cap / total / entries / aPos / aCancelled / bPos / bCancelled`，
  带默认值与 `Repr`；`Snapshot.WF` 要求 `entries.length = min total cap`，
  `wfCheck` 是可执行布尔检查。
- `snapshotOf` 从运行系统取快照，`snapshotOf_wf` 证明其良构；`restore`
  从列表重建 `Array` 并携带 `Window.size_le` 与 `Log.window_size` 证明；
  `restore?` 对不可信文本解码出的快照做容量与良构双检查，失败返回 `none`。
- 定理：`restore_base`/`restore_total`、`reopen_withinRetention_iff`
  （重开后 `withinRetention` 为真 ⇔ 保存位置在 `[snap.base, snap.total]`）、
  `restore_eventAt?_eq`、`restore_read_eq_snapshot_view`（恢复系统上的读与
  直接用快照条目构造的视图结果完全相同——裁决与交付语义都保留）、
  `restore?_snapshotOf`（活系统快照恢复必成功且得到带原证明的同一系统）、
  `restore_snapshotOf_fields`（total、窗口列表、两游标逐字段相等）。
- 文本编解码：`encodeNatSnapshot` / `decodeNatSnapshot`（带 magic 行、
  `key=value` 头、逗号分隔 Nat 条目；`decodeSnapshotKV` 用 Option do 块
  严格解析，任何缺失/非数字/坏 magic 都返回 `none`）。验收程序完成真实
  文件 `/tmp/cursor-delivery-snapshot.txt` 的写→读→解码→恢复断言。

根模块 `CursorDelivery.lean` 依次导入四个子模块；`Main.lean` 是
`lean_exe cursor_delivery` 的入口。

---

## 5. 验收程序覆盖的 46 项检查

1. **百万缓存（7 项）**：仪器化百万追加循环的过程最大尺寸、最终尺寸 256、
   total=1,000,000、base=999,744、窗口等于 `(List.range 1000000).drop 999744`、
   端点 999744/999999、以及经证明的 `appendN` 路径同样为 256；并打印耗时。
2. **确定性双读者交错（17 项）**：脚本
   `append 10/20/30 → A 读两次 → B 读三次 → B 空读 → cancelA → A 读(取消) →
   append 40 → B 读 40 → B 空读 → cancelB`；断言双方交付列表、最终游标
   （A `(2,true)`、B `(4,true)`）、15 步逐刻 `(A.pos,B.pos)` 轨迹、
   各关键动作的结果构造与游标字段、以及两条跨读者 frame 检查。
3. **重开与快照（16 项）**：百万日志的 999900/1000000/100/999744 四个位置
   裁决与读取；300 事件日志（base=44）的 250/44/0 位置；快照 WF 与字段；
   恢复后的区间判定；7 个探针位置上恢复日志与快照视图的三元组
   （结果标签/游标位置/交付值）完全一致；`restore?` 成功；文件 codec
   全字段往返与恢复等价；坏文本被拒、结构完整但 `cap=0` 的文本可解码
   （由 `restore?` 拒绝恢复）。
4. **LCG 压力（10 项）**：确定性 LCG（常数取自 MMIX）生成 200,000 个动作、
   60,318 次追加；oracle 为连续 `[0..n-1]`；双方交付列表等于 oracle 前缀、
   游标位置等于自身交付数、缓存恰为 `min(appends,256)`；200k 步逐动作隔离
   不变量；5,000 动作前缀上 `runScript` 审计轨迹与直接 `step` 折叠一致。

> 实现说明：`TraceAcc.outs` 是按时间顺序追加的**完整审计轨迹**，
> `advanceTrace` 用 `outs ++ [o]` 累积，对超长脚本是 O(n²) 的列表拷贝；
> 它属于证明用的可观测轨迹，不是题目约束的执行端事件缓存（后者是定长
> 256 的 `Window` 数组，任何脚本长度下都不增长）。因此 200k 压力用 O(n)
> 的直接 `step` 折叠（`Main.StressState`，交付列表用 `::` 后一次性反转）
> 执行，并在 5,000 前缀上交叉验证 `runScript`；任意长度脚本的轨迹正确性
> 由 `runScript_refines` 与头条定理在证明层覆盖。

---

## 6. 目录与命令

```
/workspace
├── lean-toolchain              # leanprover/lean4:4.19.0
├── lakefile.lean               # lean_lib CursorDelivery + lean_exe cursor_delivery
├── lake-manifest.json          # packages: []（无外部依赖）
├── CursorDelivery.lean         # 根模块（导入四个子模块）
├── Main.lean                    # 可执行验收套件（46 项检查，exit 0/1）
├── scripts/verify.sh            # 一键 build + 运行
└── CursorDelivery/
    ├── Core.lean                # 可执行系统 + 帧/隔离/保留/百万界引理
    ├── Spec.lean                # 抽象历史模型 + 任意交错不变量证明
    ├── Refine.lean              # 精化模拟 + 头条顺序/隔离定理
    └── Reopen.lean              # 快照/恢复/重开核验/文本 codec
```

常用命令：

```bash
lake build                       # 构建库与可执行文件
lake build CursorDelivery.Reopen # 只构建某个模块（增量）
lake exe cursor_delivery         # 运行验收套件
./scripts/verify.sh              # 上述两者的一键版本
```

构建产物：`.lake/build/bin/cursor_delivery`。快照往返样例文件在运行后生成于
`/tmp/cursor-delivery-snapshot.txt`（8 行头部 + 一行 256 个逗号分隔事件）。

---

## 7. 结论

- 两个进度不同的读者共享同一追加日志，但游标字段严格点式隔离：任一读者的
  取消、空读、淘汰或越界都不移动任何游标；游标仅在自己的 `.delivered` 时
  前进 1。
- 对**任意**动作交错（两读者的读/取消与追加的任意列表），头条定理保证
  具体有界实现的每个有效游标都按原始追加顺序读到连续绝对下标
  `初始pos … 初始pos+交付数-1`，与完整历史模型一致。
- 重开时 `reopen_withinRetention_iff` 给出可执行判定与保留区间的充要条件，
  `restore_read_eq_snapshot_view` 保证恢复后裁决与交付语义不变，文件 codec
  经真实往返验证。
- 执行端缓存由结构不变量与定理共同保证 ≤ 256（满则滑动淘汰最旧）；
  百万事件实例定理结论为恰 256，实测百万追加约 0.6 s、过程最大尺寸 256，
  200k 随机交错压力 53 ms 完成且全部断言通过。
