import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨162,38⟩ ⟨0,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨164,36⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_0 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-851968) (-360448) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-884736) (-376832) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨144,0⟩ ⟨26,-121⟩ ⟨0,0⟩ 6))))
private theorem c_2 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-884736) (-344064) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-884736) (-360448) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_4 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-819200) (-360448) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-851968) (-360448) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-360448) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leafQ3 7) (.leaf ⟨116,0⟩ ⟨-4,-8⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨5,-53⟩ ⟨0,0⟩ 2))
private theorem c_7 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-851968) (-360448) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨37,-105⟩ ⟨0,0⟩ 5) (.leaf ⟨15,62⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-884736) (-360448) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 4) (.leaf ⟨138,-6⟩ ⟨-17,-121⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨49,118⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-15,126⟩ ⟨128,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-15,-124⟩ ⟨0,0⟩ 3)))
private theorem c_9 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-884736) (-360448) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨120,-24⟩ ⟨-34,-143⟩ ⟨0,0⟩ 2) (.leaf ⟨-11,116⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_10 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-884736) (-360448) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-884736) (-360448) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-884736) (-360448) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-819200) (-360448) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-851968) (-360448) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_7 t_14
private theorem c_15 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-851968) (-360448) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX3 (.leafQ3 4) (.leaf ⟨-6,79⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,34⟩ ⟨28,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,140⟩ ⟨128,-4⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨3,116⟩ ⟨136,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨110,2⟩ ⟨-5,-144⟩ ⟨0,0⟩ 3))) (.leaf ⟨14,127⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_16 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-851968) (-360448) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-851968) (-360448) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨23,-60⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,21⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3) .skip))
private theorem c_18 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-851968) (-360448) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-851968) (-360448) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leafQ3 3) (.leaf ⟨124,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨112,-28⟩ ⟨-19,-128⟩ ⟨0,0⟩ 8)) (.leaf ⟨96,-2⟩ ⟨5,-146⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨19,89⟩ ⟨128,-8⟩ ⟨0,0⟩ 7) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_20 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-851968) (-360448) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-360448) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_6 t_21
private theorem c_22 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-360448) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_6 c_21
private def t_23 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_23 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-851968) (-294912) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-12,141⟩ ⟨112,16⟩ ⟨0,0⟩ 2) (.leaf ⟨128,8⟩ ⟨12,-117⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨102,2⟩ ⟨13,-77⟩ ⟨0,0⟩ 2) (.leaf ⟨134,2⟩ ⟨25,-115⟩ ⟨0,0⟩ 2)) (.leaf ⟨38,107⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_24 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-851968) (-294912) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-294912) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨-2,-59⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨15,-88⟩ ⟨0,0⟩ 2)) (.leaf ⟨48,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨4,79⟩ ⟨140,-2⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3)))
private theorem c_26 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-851968) (-294912) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,10⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_27 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-851968) (-294912) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-294912) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-294912) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_22 t_29
private theorem c_30 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_22 c_29

def s2_tree_93 : TwoVarTree := t_30
theorem s2_cert_93 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) s2_tree_93 = true := c_30

end DualSmale
