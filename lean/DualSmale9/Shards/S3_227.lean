import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨64,0⟩ ⟨39,-51⟩ ⟨0,0⟩ 2) (.leaf ⟨30,35⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-655360) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-655360) (327680) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨42,93⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨35,83⟩ ⟨128,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨31,58⟩ ⟨128,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨32,0⟩ ⟨41,-67⟩ ⟨0,0⟩ 5))))) .skip)
private theorem c_2 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-655360) (458752) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-655360) (393216) (131072) (131072) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_4 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-655360) (327680) (131072) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨34,123⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨24,-4⟩ ⟨5,-37⟩ ⟨0,0⟩ 8)) (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨16,95⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨20,49⟩ ⟨126,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨83,-181⟩ ⟨0,0⟩ 5))))
private theorem c_5 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-720896) (458752) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨63,-111⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 3) (.leaf ⟨13,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨14,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨8,28⟩ ⟨218,90⟩ ⟨1,-1⟩ 4) (.leaf ⟨9,10⟩ ⟨192,-16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_6 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-720896) (458752) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-720896) (458752) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-589824) (458752) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-655360) (458752) (131072) (65536) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-655360) (393216) (131072) (131072) t_10 = true := combine_splitY3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY2 t_3 t_10
private theorem c_11 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-655360) (393216) (131072) (131072) t_11 = true := combine_splitY2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨61,-112⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨70,-107⟩ ⟨0,0⟩ 3)) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨55,-116⟩ ⟨0,0⟩ 2) (.leaf ⟨7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_12 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-655360) (393216) (131072) (131072) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-655360) (393216) (131072) (131072) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-655360) (393216) (131072) (131072) t_14 = true := combine_splitY2 (by decide) c_0 c_13

def s3_tree_227 : TwoVarTree := t_14
theorem s3_cert_227 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-655360) (393216) (131072) (131072) s3_tree_227 = true := c_14

end DualSmale
