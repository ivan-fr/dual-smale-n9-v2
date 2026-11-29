import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨66,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨60,-56⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨66,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)
private theorem c_0 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-917504) (65536) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨56,48⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))
private theorem c_1 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-983040) (32768) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨14,-7⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-2,1⟩ 3)))) (.splitX3 (.leaf ⟨96,-26⟩ ⟨0,-1⟩ ⟨-1,2⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_2 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-983040) (32768) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (32768) (65536) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨134,-40⟩ ⟨0,0⟩ ⟨-1,2⟩ 3))
private theorem c_4 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-983040) (98304) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.splitX2 .skip (.leafQ3 4))) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_5 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-983040) (98304) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨120,-34⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.splitY2 (.leafQ3 2) (.splitX2 (.leafQ3 3) (.leafQ3 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_6 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-983040) (98304) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-983040) (98304) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (98304) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (65536) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_10 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (65536) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-917504) (65536) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_12 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-917504) (65536) (131072) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-917504) (65536) (131072) (65536) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (65536) (131072) (65536) t_14 = true := combine_splitY2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨66,-2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨66,-2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨52,56⟩ ⟨0,0⟩ ⟨-1,-1⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))) (.splitY2 (.splitX2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨136,-90⟩ ⟨0,0⟩ ⟨0,3⟩ 3))))
private theorem c_15 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-983040) (196608) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_16 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (196608) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-917504) (196608) (131072) (65536) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-917504) (196608) (131072) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-917504) (196608) (131072) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_20 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-983040) (163840) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_21 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-983040) (163840) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (163840) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leafQ3 3)))
private theorem c_23 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-983040) (229376) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-983040) (229376) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (229376) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (196608) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_27 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (196608) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-917504) (196608) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 7)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_29 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-917504) (196608) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-917504) (196608) (131072) (65536) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_19 t_30
private theorem c_31 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (196608) (131072) (65536) t_31 = true := combine_splitY2 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .splitY3 t_14 t_31
private theorem c_32 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (131072) (131072) (131072) t_32 = true := combine_splitY3 (by decide) c_14 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-655360) (131072) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-786432) (131072) (262144) (131072) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨66,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 .skip (.leafQ3 2))))
private theorem c_35 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-983040) (294912) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip))
private theorem c_36 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-983040) (360448) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-983040) (327680) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_38 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (327680) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-917504) (327680) (131072) (65536) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-917504) (327680) (131072) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-917504) (327680) (131072) (65536) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 5)) (.splitX3 .skip (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_42 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (294912) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 .skip (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_43 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (360448) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (327680) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_45 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (327680) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-917504) (327680) (131072) (65536) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_47 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-917504) (327680) (131072) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-917504) (327680) (131072) (65536) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_41 t_48
private theorem c_49 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (327680) (131072) (65536) t_49 = true := combine_splitY2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip) (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip)))
private theorem c_50 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-983040) (458752) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_51 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (425984) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 2)) (.leaf ⟨128,0⟩ ⟨-2,1⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leafQ3 3))))
private theorem c_52 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (491520) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (458752) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-917504) (458752) (131072) (65536) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-917504) (458752) (131072) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-917504) (458752) (131072) (65536) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.splitX3 .skip (.leafQ3 2))) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 2)))) (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.splitX3 .skip (.leafQ3 2)))))
private theorem c_57 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (458752) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_58 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-851968) (425984) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 .skip (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-1⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))) (.splitX3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-851968) (425984) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (425984) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 2) (.leafQ3 5)))
private theorem c_61 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-851968) (491520) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.splitX2 .skip (.leafQ3 2))) (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,1⟩ 2)))) (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_62 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-851968) (491520) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (491520) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (458752) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX3 t_57 t_64
private theorem c_65 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-917504) (458752) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_57 c_64
private def t_66 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip))))
private theorem c_66 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-917504) (458752) (131072) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-917504) (458752) (131072) (65536) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_56 t_67
private theorem c_68 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (458752) (131072) (65536) t_68 = true := combine_splitY2 (by decide) c_56 c_67
private def t_69 : TwoVarTree := .splitY3 t_49 t_68
private theorem c_69 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (393216) (131072) (131072) t_69 = true := combine_splitY3 (by decide) c_49 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_70 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-655360) (393216) (131072) (131072) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-786432) (393216) (262144) (131072) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_34 t_71
private theorem c_72 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-786432) (262144) (262144) (262144) t_72 = true := combine_splitY3 (by decide) c_34 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (-262144) (262144) (262144) (262144) (-786432) (262144) (262144) (262144) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (-786432) (262144) (262144) (262144) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (-262144) (262144) (262144) (262144) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (-524288) (262144) (524288) (262144) t_76 = true := combine_splitX3 (by decide) c_74 c_75

def s3_tree_0 : TwoVarTree := t_76
theorem s3_cert_0 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (-524288) (262144) (524288) (262144) s3_tree_0 = true := c_76

end DualSmale
