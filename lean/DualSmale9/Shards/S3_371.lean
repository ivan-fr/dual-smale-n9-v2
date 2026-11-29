import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨148,10⟩ ⟨1,-1⟩ ⟨0,0⟩ 6)
private theorem c_2 : checkTwoVarTree true (393216) (720896) (131072) (65536) (589824) (557056) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨56,75⟩ ⟨0,0⟩ ⟨88,0⟩ 1) .skip)))))
private theorem c_3 : checkTwoVarTree true (327680) (720896) (65536) (65536) (589824) (622592) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨85,-102⟩ 1))) (.splitX2 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨78,-107⟩ 1) (.leaf ⟨88,-2⟩ ⟨0,0⟩ ⟨99,-120⟩ 2)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨36,-53⟩ 1) (.leaf ⟨59,61⟩ ⟨0,0⟩ ⟨132,-8⟩ 2))))))
private theorem c_4 : checkTwoVarTree true (458752) (720896) (65536) (65536) (589824) (622592) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (393216) (720896) (131072) (65536) (589824) (622592) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (393216) (720896) (131072) (65536) (589824) (589824) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (393216) (655360) (131072) (131072) (589824) (589824) (65536) (65536) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (393216) (589824) (131072) (65536) (720896) (557056) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))) .skip)
private theorem c_9 : checkTwoVarTree true (327680) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨87,89⟩ ⟨0,0⟩ ⟨132,0⟩ 1)) (.splitY2 (.leaf ⟨49,53⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.splitX2 (.leaf ⟨120,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 3) (.leaf ⟨61,110⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))))
private theorem c_10 : checkTwoVarTree true (458752) (720896) (65536) (65536) (688128) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨140,115⟩ ⟨0,0⟩ ⟨112,0⟩ 2)) (.splitX2 (.splitX3 (.leaf ⟨117,108⟩ ⟨0,0⟩ ⟨128,0⟩ 1) .skip) (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨69,-62⟩ 1) (.leaf ⟨121,90⟩ ⟨0,0⟩ ⟨128,0⟩ 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨99,-97⟩ 2) (.leaf ⟨71,52⟩ ⟨0,0⟩ ⟨108,-8⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (458752) (720896) (65536) (65536) (753664) (557056) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (458752) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (393216) (720896) (131072) (65536) (720896) (557056) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (393216) (655360) (131072) (131072) (720896) (557056) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (393216) (589824) (131072) (65536) (720896) (622592) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (327680) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨117,102⟩ ⟨0,0⟩ ⟨128,-16⟩ 1) .skip)) (.splitX2 (.splitX3 (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨101,-115⟩ 1) (.leaf ⟨65,61⟩ ⟨0,0⟩ ⟨144,0⟩ 2)) (.splitX3 (.leaf ⟨122,0⟩ ⟨7,-14⟩ ⟨88,-97⟩ 2) (.leaf ⟨65,67⟩ ⟨0,0⟩ ⟨128,0⟩ 2))))
private theorem c_17 : checkTwoVarTree true (458752) (720896) (65536) (65536) (688128) (606208) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨37,43⟩ ⟨0,0⟩ ⟨112,4⟩ 3) .skip) (.splitX3 (.splitY3 (.leaf ⟨31,29⟩ ⟨0,0⟩ ⟨64,-4⟩ 1) (.leaf ⟨62,59⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitY3 (.leaf ⟨65,54⟩ ⟨12,-5⟩ ⟨128,-10⟩ 3) (.leaf ⟨39,53⟩ ⟨0,0⟩ ⟨128,24⟩ 2)))))
private theorem c_18 : checkTwoVarTree true (458752) (720896) (65536) (65536) (688128) (638976) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (458752) (720896) (65536) (65536) (688128) (622592) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨52,51⟩ ⟨0,0⟩ ⟨112,4⟩ 3) .skip))) .skip)
private theorem c_20 : checkTwoVarTree true (458752) (720896) (65536) (65536) (753664) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (458752) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (393216) (720896) (131072) (65536) (720896) (622592) (65536) (32768) t_22 = true := combine_splitX2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY2 t_15 t_22
private theorem c_23 : checkTwoVarTree true (393216) (655360) (131072) (131072) (720896) (622592) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitY3 t_14 t_23
private theorem c_24 : checkTwoVarTree true (393216) (655360) (131072) (131072) (720896) (589824) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_14 c_23
private def t_25 : TwoVarTree := .splitX3 t_7 t_24
private theorem c_25 : checkTwoVarTree true (393216) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_25 = true := combine_splitX3 (by decide) c_7 c_24
private def t_26 : TwoVarTree := .splitX2 t_0 t_25
private theorem c_26 : checkTwoVarTree true (262144) (655360) (262144) (131072) (655360) (589824) (131072) (65536) t_26 = true := combine_splitX2 (by decide) c_0 c_25

def s3_tree_371 : TwoVarTree := t_26
theorem s3_cert_371 : checkTwoVarTree true (262144) (655360) (262144) (131072) (655360) (589824) (131072) (65536) s3_tree_371 = true := c_26

end DualSmale
