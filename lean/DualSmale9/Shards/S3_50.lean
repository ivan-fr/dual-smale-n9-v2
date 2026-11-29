import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (-983040) (65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨40,-11⟩ ⟨0,-16⟩ 7) .skip) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨7,-12⟩ 3)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨124,2⟩ ⟨19,-40⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨8,-11⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨88,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨112,28⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 (.leaf ⟨56,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨40,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)))) .skip)
private theorem c_1 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-1015808) (32768) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-950272) (32768) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (32768) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨21,-41⟩ 5) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨8,-11⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨29,-1⟩ ⟨4,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨9,-11⟩ 2)))
private theorem c_4 : checkTwoVarTree true (-704512) (802816) (16384) (16384) (-1015808) (98304) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨98,0⟩ ⟨17,-38⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨23,-62⟩ 4) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨25,-62⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,-10⟩ ⟨17,-41⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-14⟩ ⟨13,-40⟩ 3))) (.leaf ⟨40,-4⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))
private theorem c_5 : checkTwoVarTree true (-671744) (802816) (16384) (16384) (-1015808) (81920) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨43,0⟩ ⟨8,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨142,2⟩ ⟨28,-61⟩ 4)) (.leaf ⟨0,0⟩ ⟨62,-6⟩ ⟨9,-20⟩ 6)) (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨8,-11⟩ 7))
private theorem c_6 : checkTwoVarTree true (-671744) (802816) (16384) (16384) (-1015808) (114688) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-671744) (802816) (16384) (16384) (-1015808) (98304) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (-1015808) (98304) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (-688128) (835584) (32768) (16384) (-1015808) (98304) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-1015808) (98304) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_11 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-950272) (98304) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (98304) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_3 t_12
private theorem c_13 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (65536) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitX2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-983040) (65536) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_15 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-851968) (65536) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-917504) (65536) (131072) (65536) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨88,2⟩ ⟨15,-22⟩ 3) (.leaf ⟨0,0⟩ ⟨70,4⟩ ⟨9,-10⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨88,2⟩ ⟨16,-21⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨1,-1⟩ 3)))
private theorem c_18 : checkTwoVarTree true (-704512) (802816) (16384) (16384) (-1015808) (163840) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,8⟩ ⟨22,-37⟩ 2) (.leaf ⟨0,0⟩ ⟨83,152⟩ ⟨80,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨25,-2⟩ ⟨4,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨17,-21⟩ 6)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨23,-35⟩ 4) (.leaf ⟨0,0⟩ ⟨124,-4⟩ ⟨23,-38⟩ 3)) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨9,-10⟩ 7)))
private theorem c_19 : checkTwoVarTree true (-671744) (802816) (16384) (16384) (-1015808) (163840) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (-1015808) (163840) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-688128) (835584) (32768) (16384) (-1015808) (163840) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-1015808) (163840) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_23 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-950272) (163840) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (163840) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨17,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨19,-20⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨45,-4⟩ ⟨8,-16⟩ 5) (.leaf ⟨0,0⟩ ⟨104,-12⟩ ⟨15,-22⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨23,-4⟩ ⟨4,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨24,0⟩ ⟨4,-5⟩ 5)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨5,-5⟩ 6))) .skip)
private theorem c_25 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (229376) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-983040) (196608) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_28 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-917504) (196608) (131072) (65536) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_16 t_29
private theorem c_30 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-917504) (131072) (131072) (131072) t_30 = true := combine_splitY3 (by decide) c_16 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (-917504) (131072) (131072) (131072) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-917504) (131072) (131072) (131072) t_32 = true := combine_splitY2 (by decide) c_30 c_31

def s3_tree_50 : TwoVarTree := t_32
theorem s3_cert_50 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-917504) (131072) (131072) (131072) s3_tree_50 = true := c_32

end DualSmale
