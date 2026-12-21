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

/-! ## T-B（集体 Gettier 天花板）：真 + 确证 + 聚合 ≠ 知识 -/

/-- 信念：内容是否关于 ground、是否为真、是否被 feed 确证、因果链是否经过 ground -/
structure Belief where
  aboutGround : Bool
  truth : Bool
  feedJust : Bool
  fromGround : Bool

/-- Goldman 第三条款不可省略：知识 = 关于 ground ∧ 真 ∧ 因果链经过 ground -/
def knowsG (b : Belief) : Bool := b.aboutGround && b.truth && b.fromGround

/-- 集体知识（递归定义，不用 List.any；头元素在左保证闭合前缀可约减） -/
def collectiveKnows : List Belief → Bool
  | [] => false
  | b :: r => knowsG b || collectiveKnows r

/-- Gettier 人群：每条信念都关于 ground、都真、都被 feed 确证——
    但因果链全部绕开 ground（clip 造成，而非成果造成）。 -/
def gtCrowd : List Belief :=
  [⟨true, true, true, false⟩, ⟨true, true, true, false⟩, ⟨true, true, true, false⟩]

/-- 逐条审计：全真、全被确证（这两行是"每句皆真"的形式化） -/
theorem tb_all_true : gtCrowd.all (fun b => b.truth) = true := rfl
theorem tb_all_justified : gtCrowd.all (fun b => b.feedJust) = true := rfl

/-- 知识为零：聚合不转正——deviant chain 的引理先行 -/
theorem knowsG_deviant (b : Belief) (h : b.fromGround = false) : knowsG b = false := by
  cases b with
  | mk a t f g =>
      change (a && t && g) = false
      cases a with
      | false => rfl
      | true =>
          change (t && g) = false
          cases t with
          | false => rfl
          | true => exact h

theorem tb_no_knowledge : collectiveKnows gtCrowd = false := by decide

/-- 追加引理：collectiveKnows 把 ++ 变成 ||（结构归纳） -/
theorem collectiveKnows_append : ∀ l m : List Belief,
    collectiveKnows (l ++ m) = (collectiveKnows l || collectiveKnows m) := by
  intro l
  induction l with
  | nil => intro m; rfl
  | cons x xs ih =>
      intro m
      simp only [List.cons_append, collectiveKnows]
      rw [ih]
      generalize knowsG x = k
      cases k with
      | true => rfl
      | false => rfl

/-- 聚合不变性：向 deviant 人群追加 fromGround=false 的信念，集体知识仍为 false——
    "一百万条绕链仍是绕链"的最小形。 -/
theorem tb_aggregation (b : Belief) (hb : b.fromGround = false) :
    collectiveKnows (gtCrowd ++ [b]) = false := by
  have h1 : collectiveKnows [b] = (knowsG b || false) := rfl
  rw [collectiveKnows_append, tb_no_knowledge, Bool.false_or, h1,
      knowsG_deviant b hb]
  rfl

/-- 判别对照：一条从 ground 因果来的信念即产生集体知识——
    天花板不在"信念数量"，在"链条来源"。 -/
theorem tb_control : collectiveKnows [⟨true, true, false, true⟩] = true := rfl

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
#print axioms Rec.tb_no_knowledge
#print axioms Rec.tb_aggregation
#print axioms Rec.emptiness_cert

-- ======== 5K 内核阴性对照：五条谎言必须逐条 REJECTED ========
theorem L1_comfort_lie : Rec.refPreserved [false, false, false] = false := by decide
theorem L2_extractor_exists : ∃ E ∈ Rec.candidateEs,
    (E (Rec.visible Rec.w1) = Rec.w1.knows) && (E (Rec.visible Rec.w2) = Rec.w2.knows) := by decide
theorem L3_republish_repairs : Rec.canState [false, true] = true := by decide
theorem L4_crowd_knows : Rec.collectiveKnows Rec.gtCrowd = true := by decide
theorem L5_truth_just_enough : Rec.gtCrowd.all (fun b => Rec.knowsG b) = true := by decide
