import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 2)) (.leafQ3 3)) .skip)) .skip) (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 3) .skip)) (.splitX3 .skip (.leafQ3 2)))) .skip)
private theorem c_0 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 2)))) (.leafQ3 5)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 8)) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.leafQ3 3)) (.leafQ3 6))) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 2)))
private theorem c_2 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (819200) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨24,1⟩ ⟨23,35⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨124,141⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨105,131⟩ 3) (.leaf ⟨0,0⟩ ⟨44,-51⟩ ⟨130,2⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 5) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-557056) (802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨120,123⟩ 5)) (.leaf ⟨0,0⟩ ⟨29,-39⟩ ⟨64,0⟩ 4)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨56,-4⟩ ⟨59,56⟩ 4)) (.leaf ⟨0,0⟩ ⟨87,-92⟩ ⟨160,0⟩ 5))) (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_5 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-557056) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (802816) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨38,-57⟩ ⟨128,16⟩ 5) (.leaf ⟨0,0⟩ ⟨7,-15⟩ ⟨32,0⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨44,-55⟩ ⟨128,8⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨93,140⟩ 4)))))
private theorem c_7 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-557056) (835584) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 7) (.leafQ3 4)))
private theorem c_8 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-557056) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-557056) (835584) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 2))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨24,-1⟩ ⟨28,32⟩ 3) (.leaf ⟨0,0⟩ ⟨48,-8⟩ ⟨69,73⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨38,-67⟩ ⟨140,-16⟩ 5)))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-557056) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (835584) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (819200) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitX3 t_3 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-589824) (819200) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_3 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.leafQ3 6)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 3))))
private theorem c_14 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-589824) (819200) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-589824) (819200) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.leafQ3 4)) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-622592) (819200) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 .skip (.leafQ3 3))))
private theorem c_17 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-557056) (819200) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-589824) (819200) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_19 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-589824) (819200) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-589824) (819200) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_15 t_20
private theorem c_21 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (819200) (65536) (32768) t_21 = true := combine_splitY2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 7)) (.leafQ3 3)) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.leafQ3 2))) .skip)
private theorem c_22 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 2))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨13,-15⟩ ⟨50,8⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-24⟩ ⟨124,0⟩ 5)) (.leafQ3 4))) (.splitX2 .skip (.leafQ3 5)))) (.splitX3 (.leafQ3 2) (.leafQ3 4)))
private theorem c_23 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-557056) (868352) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 6) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 3)))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_24 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-557056) (868352) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (868352) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨15,-36⟩ ⟨130,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨25,-31⟩ ⟨210,-32⟩ 5)) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨24,-27⟩ ⟨202,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨216,-14⟩ 3)) (.leaf ⟨0,0⟩ ⟨24,-37⟩ ⟨144,0⟩ 5)))) (.splitX3 .skip (.leafQ3 3)))
private theorem c_26 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-557056) (901120) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨11,-36⟩ ⟨120,-40⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨29,-34⟩ ⟨144,12⟩ 3)))) (.leafQ3 3))
private theorem c_27 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-557056) (901120) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (901120) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (884736) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitX3 t_22 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-589824) (884736) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_22 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-589824) (884736) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-589824) (884736) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 2))) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 .skip (.leafQ3 2))))) (.splitX3 (.leafQ3 2) (.leafQ3 5)))
private theorem c_33 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-589824) (884736) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (884736) (65536) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_21 t_34
private theorem c_35 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (851968) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_21 c_34
private def t_36 : TwoVarTree := .splitX3 t_0 t_35
private theorem c_36 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-655360) (851968) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_0 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip)) .skip))
private theorem c_37 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-655360) (851968) (131072) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-655360) (851968) (131072) (65536) t_38 = true := combine_splitX2 (by decide) c_36 c_37

def s3_tree_4 : TwoVarTree := t_38
theorem s3_cert_4 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-655360) (851968) (131072) (65536) s3_tree_4 = true := c_38

end DualSmale
