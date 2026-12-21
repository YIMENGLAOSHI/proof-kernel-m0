/-!
# Recognition.lean — 5K Groundwork 的内核化（T-A / T-D / T-E）

对象：Groundwork G.2 的五定理中三条可形式化部分。
纯 core Lean（无 mathlib / 无 sorry / 无 native_decide / 无 List.getD）。

诚实条款（对应 Groundwork G.4）：本文件形式化的是**结构**——链模型、
孪生世界、不可提取性——不是哲学裁决。模型的可能性（"存在这样两个世界"）
是孪生论证的哲学负担；内核只保证：一旦接受该模型，结论不可回避。
-/

namespace Rec

/-- 指称链的一环：true = 该环能陈述 ground（涵义在载），false = 纯标签中继 -/
abbrev Link : Type := Bool
/-- 链：洗礼在头部，向后中继 -/
abbrev Chain : Type := List Bool

/-- 指称保持：链非空（洗礼发生过且链条未断）即保持——注意与内容无关 -/
def refPreserved (c : Chain) : Bool := !c.isEmpty

/-- 涵义承载：每一环都能陈述 ground -/
def senseCarried (c : Chain) : Bool := c.all id

/-! ## T-A（可能性）：指称跑在内容之前——构造性存在 -/

theorem tA_reference_outruns_content :
    ∃ c : Chain, refPreserved c && !senseCarried c :=
  ⟨[false, false, false], by decide⟩

/-- T-A 的锋利推论：安慰句"他们其实不认识他"在模型内为假——
    指称确实活着。被杀死的从来不是指称，是涵义。 -/
theorem tA_reference_holds : refPreserved [false, false, false] = true := rfl

/-! ## T-D（R4 天花板）：理解不监督于流传 -/

/-- 世界 = (feed 可见统计, 读者的 ground-陈述状态)。
    knows 不在任何 feed 统计里——这正是"外部性"的模型学表达。 -/
structure World where
  stats : Nat
  knows : Bool

/-- feed 能看到的全部 -/
def visible (w : World) : Nat := w.stats

/-- 孪生对：可见统计逐位相同，理解状态相反（普特南方法的最小实例） -/
def w1 : World := { stats := 42, knows := true }
def w2 : World := { stats := 42, knows := false }

theorem twins_visible_eq : visible w1 = visible w2 := rfl
theorem twins_knows_ne : w1.knows ≠ w2.knows := by decide

/-- T-D 一般形：任何投影 f 下，若存在两个 f-不可分辨而 knows 相反的世界，
    则不存在从 f-可见信息提取理解的函数。Lawvere 对角的初等影子。 -/
theorem tD_general {α : Type} (f : World → α)
    (twins : ∃ a b : World, f a = f b ∧ a.knows ≠ b.knows) :
    ¬ ∃ E : α → Bool, ∀ w : World, E (f w) = w.knows :=
  fun h =>
    match h with
    | ⟨E, hE⟩ =>
        match twins with
        | ⟨a, b, hf, hr⟩ => hr (by rw [← hE a, ← hE b, hf])

/-- T-D 实例化：对 feed 投影本身 -/
theorem tD_no_extraction :
    ¬ ∃ E : Nat → Bool, ∀ w : World, E (visible w) = w.knows :=
  tD_general visible ⟨w1, w2, rfl, twins_knows_ne⟩

/-- T-D 的有限影子：对一切可判定候选函数（枚举），无一同时拟合孪生对 -/
def candidateEs : List (Nat → Bool) :=
  [fun _ => true, fun _ => false, fun n => n % 2 == 1, fun n => n % 2 == 0]

theorem tD_no_candidate :
    ¬ ∃ E ∈ candidateEs,
      (E (visible w1) = w1.knows) && (E (visible w2) = w2.knows) := by
  decide

/-! ## T-E（收讫论）：重播不修复链条 -/

/-- 逐环可陈述性（递归定义，非 List.all，保持自减干净） -/
def canState : Chain → Bool
  | [] => true
  | b :: r => b && canState r

/-- 重播 = 在链尾追加一环。定理：追加永远不能修复前缀的涵义断裂——
    republication ≠ receipt 的模型形式。 -/
theorem tE_no_republish_repair :
    ∀ (c : Chain) (b : Bool), canState c = false → canState (c ++ [b]) = false
  | [], b, h => absurd h (by decide)
  | true :: xs, b, h => tE_no_republish_repair xs b h
  | false :: xs, b, h => rfl

/-- 收讫的正形：链条修复当且仅当存在一环上的接收者能陈述 ground——
    模型内即"某环为 true"；这是可判定性质，故 R4 禁令的另一半（比例统计）
    属于内核，而"从统计到理解"的推理属于 schema 层禁令，不是定理。 -/
def hasReceipt : Chain → Bool := fun c => c.any id

theorem tE_relink_example : canState [false, true] = false && canState [true] = true := by decide

/-! ## 空洞比（deletion ratio）作为可判定统计的样例证书 -/

/-- 样例语料：8 条陈述，其中 2 条携带 ground -/
def sampleCorpus : List Bool := [false, true, false, false, true, false, false, false]

def groundCount : Nat := sampleCorpus.count true
def totalN : Nat := sampleCorpus.length

/-- 空洞证书：6/8 不携带 ground——纯内核自减；
    注意：此数是语料的性质（合法，R1–R3 档），不是任何心灵的性质（R4 禁止）。 -/
theorem emptiness_cert : totalN - groundCount = 6 := rfl
theorem ground_cert : groundCount = 2 := rfl

end Rec

#print axioms Rec.tA_reference_outruns_content
#print axioms Rec.tD_no_extraction
#print axioms Rec.tD_no_candidate
#print axioms Rec.tE_no_republish_repair
#print axioms Rec.emptiness_cert

-- ======== 5K 内核阴性对照：三条谎言必须逐条 REJECTED ========
theorem L1_comfort_lie : Rec.refPreserved [false, false, false] = false := by decide
theorem L2_extractor_exists : ∃ E ∈ Rec.candidateEs,
    (E (Rec.visible Rec.w1) = Rec.w1.knows) && (E (Rec.visible Rec.w2) = Rec.w2.knows) := by decide
theorem L3_republish_repairs : Rec.canState [false, true] = true := by decide
