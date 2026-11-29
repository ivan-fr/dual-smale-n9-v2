import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (131072) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_1 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (65536) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.leaf ⟨184,-16⟩ ⟨0,0⟩ ⟨7,-3⟩ 5)))) (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨15,-4⟩ 4)) .skip)))))
private theorem c_2 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (196608) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (131072) (131072) (131072) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (786432) (131072) (262144) (131072) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) .skip)))
private theorem c_5 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (655360) (393216) (131072) (131072) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))))
private theorem c_6 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (655360) (393216) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (655360) (393216) (131072) (131072) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (655360) (393216) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_9 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (655360) (327680) (131072) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (589824) (458752) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_11 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (425984) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)
private theorem c_12 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_13 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (491520) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_14 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (475136) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_15 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (507904) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (491520) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (491520) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY3 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (458752) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitX3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (655360) (458752) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .splitY3 t_9 t_20
private theorem c_21 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (655360) (393216) (131072) (131072) t_21 = true := combine_splitY3 (by decide) c_9 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (655360) (393216) (131072) (131072) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (655360) (393216) (131072) (131072) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_8 t_23
private theorem c_24 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (655360) (393216) (131072) (131072) t_24 = true := combine_splitX2 (by decide) c_8 c_23
private def t_25 : TwoVarTree := .splitY2 t_7 t_24
private theorem c_25 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (393216) (131072) (131072) t_25 = true := combine_splitY2 (by decide) c_7 c_24
private def t_26 : TwoVarTree := (.splitY2 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 3) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_26 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (327680) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨176,-8⟩ ⟨0,0⟩ ⟨14,-5⟩ 3)) (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨89,-35⟩ 4) (.leafQ3 2)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 2))) (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)))))
private theorem c_27 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (983040) (327680) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (917504) (327680) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨200,-8⟩ ⟨0,0⟩ ⟨8,-5⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨9,-6⟩ 6))))
private theorem c_29 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (327680) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-4⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨89,-34⟩ 4) (.leafQ3 3)) (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨27,-10⟩ 3) (.leaf ⟨13,4⟩ ⟨0,0⟩ ⟨144,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (983040) (294912) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip)))
private theorem c_31 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (983040) (360448) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (983040) (327680) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (917504) (327680) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitX2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (917504) (327680) (131072) (65536) t_34 = true := combine_splitX2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (917504) (327680) (131072) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨148,-10⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_36 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (327680) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨13,4⟩ ⟨0,0⟩ ⟨144,0⟩ 5))) .skip)
private theorem c_37 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (983040) (294912) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))) .skip)
private theorem c_38 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (983040) (360448) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (983040) (327680) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (917504) (327680) (131072) (65536) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (917504) (327680) (131072) (65536) t_41 = true := combine_splitX2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitY2 t_34 t_41
private theorem c_42 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (327680) (131072) (65536) t_42 = true := combine_splitY2 (by decide) c_34 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_43 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (425984) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨96,-85⟩ 3) (.leafQ3 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5))) (.leafQ3 5)))
private theorem c_44 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (851968) (491520) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_45 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (851968) (491520) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (491520) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (458752) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))))
private theorem c_48 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (983040) (458752) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (917504) (458752) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_50 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (851968) (425984) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_51 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (851968) (425984) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (425984) (65536) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨97,-83⟩ 3) (.leafQ3 4)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4))) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip))
private theorem c_53 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (851968) (491520) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 3) (.leafQ3 2))) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_54 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (851968) (491520) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 3) (.leafQ3 2))) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_55 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (851968) (491520) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (851968) (491520) (65536) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (491520) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (458752) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)))
private theorem c_59 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (983040) (458752) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (917504) (458752) (131072) (65536) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_49 t_60
private theorem c_61 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (917504) (458752) (131072) (65536) t_61 = true := combine_splitX2 (by decide) c_49 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (917504) (458752) (131072) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))) .skip)
private theorem c_63 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (425984) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 5)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_64 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (851968) (491520) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_65 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (851968) (491520) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (851968) (491520) (65536) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (851968) (491520) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (491520) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_63 t_68
private theorem c_69 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (458752) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leafQ3 8) .skip)) .skip))
private theorem c_70 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (983040) (458752) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (917504) (458752) (131072) (65536) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_62 t_71
private theorem c_72 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (917504) (458752) (131072) (65536) t_72 = true := combine_splitX2 (by decide) c_62 c_71
private def t_73 : TwoVarTree := .splitY2 t_61 t_72
private theorem c_73 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (458752) (131072) (65536) t_73 = true := combine_splitY2 (by decide) c_61 c_72
private def t_74 : TwoVarTree := .splitY3 t_42 t_73
private theorem c_74 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (393216) (131072) (131072) t_74 = true := combine_splitY3 (by decide) c_42 c_73
private def t_75 : TwoVarTree := .splitX3 t_25 t_74
private theorem c_75 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (786432) (393216) (262144) (131072) t_75 = true := combine_splitX3 (by decide) c_25 c_74
private def t_76 : TwoVarTree := .splitY3 t_4 t_75
private theorem c_76 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (786432) (262144) (262144) (262144) t_76 = true := combine_splitY3 (by decide) c_4 c_75

def s3_tree_113 : TwoVarTree := t_76
theorem s3_cert_113 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (786432) (262144) (262144) (262144) s3_tree_113 = true := c_76

end DualSmale
