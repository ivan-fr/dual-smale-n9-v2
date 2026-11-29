import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨-1,2⟩ ⟨136,-40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨138,-38⟩ ⟨0,0⟩ 5))) (.splitY2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_0 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_1 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_2 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-425984) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-458752) (819200) (65536) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨144,-26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) .skip) (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨-1,2⟩ ⟨136,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,2⟩ ⟨160,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,2⟩ ⟨136,-70⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_5 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-458752) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.leafQ3 4)))
private theorem c_6 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-491520) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 3) (.leafQ3 2)))
private theorem c_7 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-425984) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-458752) (819200) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,-1⟩ 2) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨-2,3⟩ ⟨184,-48⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_9 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-458752) (819200) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-458752) (819200) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-458752) (819200) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_4 t_11
private theorem c_12 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-458752) (819200) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-458752) (884736) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 5))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 3))))
private theorem c_14 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-458752) (884736) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-458752) (884736) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨-1,2⟩ ⟨156,-86⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.leafQ3 2)) .skip))
private theorem c_16 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-458752) (884736) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨7,-3⟩ 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_17 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-491520) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-1⟩ 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_18 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-425984) (884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-458752) (884736) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-458752) (884736) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitY2 t_15 t_20
private theorem c_21 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-458752) (884736) (65536) (32768) t_21 = true := combine_splitY2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitY3 t_12 t_21
private theorem c_22 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-458752) (851968) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_12 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨138,-62⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨136,-56⟩ ⟨0,0⟩ 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2))))
private theorem c_23 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-360448) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leaf ⟨-2,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨-1,2⟩ ⟨96,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,2⟩ ⟨80,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,2⟩ ⟨74,-16⟩ ⟨0,0⟩ 4))))
private theorem c_24 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-294912) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_26 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-360448) (819200) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_27 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-294912) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-327680) (819200) (65536) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitX3 (.leaf ⟨-2,3⟩ ⟨176,-42⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-2,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_30 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-327680) (819200) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,3⟩ ⟨168,-42⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨80,-36⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,2⟩ ⟨96,-54⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨-2,1⟩ ⟨136,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,0⟩ ⟨204,0⟩ ⟨3,-1⟩ 3)))
private theorem c_31 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-327680) (819200) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.leaf ⟨-1,2⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_32 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-327680) (819200) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-327680) (819200) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-327680) (819200) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-327680) (819200) (65536) (32768) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_36 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-360448) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.splitY2 (.leaf ⟨-2,0⟩ ⟨200,20⟩ ⟨3,1⟩ 3) (.leaf ⟨-2,3⟩ ⟨160,-36⟩ ⟨0,0⟩ 2)) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_37 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-294912) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_39 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-327680) (884736) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,16⟩ ⟨1,0⟩ 2)) .skip) (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 4))) .skip)
private theorem c_41 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-327680) (884736) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.splitX2 (.leaf ⟨-2,3⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,0⟩ ⟨1,0⟩ 5)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_42 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-327680) (884736) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,0⟩ ⟨200,0⟩ ⟨1,0⟩ 5) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2)) .skip))
private theorem c_43 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-327680) (884736) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-327680) (884736) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-327680) (884736) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY2 t_40 t_45
private theorem c_46 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-327680) (884736) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitY3 t_35 t_46
private theorem c_47 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-327680) (851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_35 c_46
private def t_48 : TwoVarTree := .splitX3 t_22 t_47
private theorem c_48 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-393216) (851968) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_22 c_47

def s3_tree_107 : TwoVarTree := t_48
theorem s3_cert_107 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-393216) (851968) (131072) (65536) s3_tree_107 = true := c_48

end DualSmale
