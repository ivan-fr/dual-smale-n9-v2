import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨204,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨208,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 (.leaf ⟨200,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX2 .skip (.leaf ⟨200,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 2))))))
private theorem c_0 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-917504) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨87,-94⟩ ⟨0,0⟩ 3) .skip))))))) .skip)))) .skip)
private theorem c_1 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-917504) (655360) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨176,-32⟩ ⟨0,0⟩ 2)))))))) .skip)
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-917504) (655360) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨176,-8⟩ ⟨14,-5⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,4⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-917504) (655360) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨104,-16⟩ ⟨141,-83⟩ ⟨0,0⟩ 3) (.leaf ⟨52,21⟩ ⟨118,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨117,-52⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨29,11⟩ ⟨108,0⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_4 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-917504) (655360) (131072) (131072) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-917504) (655360) (131072) (131072) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-917504) (655360) (131072) (131072) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-983040) (589824) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨100,-79⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_8 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-851968) (589824) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨124,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨14,6⟩ ⟨57,-2⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨168,-16⟩ ⟨0,0⟩ 2))))
private theorem c_9 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-851968) (589824) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨16,0⟩ ⟨78,-69⟩ ⟨0,0⟩ 5) (.leaf ⟨28,15⟩ ⟨134,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨90,-91⟩ ⟨0,0⟩ 3) (.leaf ⟨5,3⟩ ⟨42,-12⟩ ⟨0,0⟩ 5)) (.leaf ⟨13,6⟩ ⟨128,-16⟩ ⟨0,0⟩ 2))))
private theorem c_10 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-851968) (589824) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-851968) (589824) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-851968) (589824) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitX3 t_7 t_12
private theorem c_13 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (589824) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨196,-44⟩ ⟨0,0⟩ 2))) .skip))))
private theorem c_14 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (720896) (131072) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (655360) (131072) (131072) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-983040) (589824) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨56,0⟩ ⟨69,-69⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨96,0⟩ ⟨117,-128⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨57,-73⟩ ⟨0,0⟩ 5)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨56,4⟩ ⟨159,-145⟩ ⟨0,0⟩ 3)) .skip)))))
private theorem c_17 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-851968) (589824) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨13,15⟩ ⟨64,2⟩ ⟨0,0⟩ 5)) .skip))) (.splitX2 (.splitY2 (.leaf ⟨58,63⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨80,16⟩ ⟨134,-113⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨72,-2⟩ ⟨108,-139⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨64,0⟩ ⟨141,-159⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨155,-168⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨29,29⟩ ⟨182,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨26,31⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))
private theorem c_18 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-851968) (589824) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-851968) (589824) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨19,16⟩ ⟨130,-6⟩ ⟨0,0⟩ 7) (.leaf ⟨13,7⟩ ⟨108,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨19,15⟩ ⟨160,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨70,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨152,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨19,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_20 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-851968) (589824) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨20,15⟩ ⟨152,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,7⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨80,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,7⟩ ⟨112,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_21 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-851968) (589824) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-851968) (589824) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-851968) (589824) (65536) (65536) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX3 t_16 t_23
private theorem c_24 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (589824) (131072) (65536) t_24 = true := combine_splitX3 (by decide) c_16 c_23
private def t_25 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨176,-16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨5,7⟩ ⟨140,16⟩ ⟨0,0⟩ 6) (.leaf ⟨13,7⟩ ⟨176,-12⟩ ⟨0,0⟩ 2))) .skip))))
private theorem c_25 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (720896) (131072) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (655360) (131072) (131072) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_15 t_26
private theorem c_27 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-917504) (655360) (131072) (131072) t_27 = true := combine_splitY2 (by decide) c_15 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨29,12⟩ ⟨80,0⟩ ⟨0,0⟩ 3) (.leaf ⟨29,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip))) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨192,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨192,0⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_28 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-917504) (655360) (131072) (131072) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-917504) (655360) (131072) (131072) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_6 t_29
private theorem c_30 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-917504) (655360) (131072) (131072) t_30 = true := combine_splitY2 (by decide) c_6 c_29
private def t_31 : TwoVarTree := .splitX2 t_1 t_30
private theorem c_31 : checkTwoVarTree true (786432) (393216) (262144) (131072) (-917504) (655360) (131072) (131072) t_31 = true := combine_splitX2 (by decide) c_1 c_30
private def t_32 : TwoVarTree := .splitY2 t_0 t_31
private theorem c_32 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-917504) (655360) (131072) (131072) t_32 = true := combine_splitY2 (by decide) c_0 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY3 (.leaf ⟨208,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 7)))))
private theorem c_33 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-655360) (655360) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_34 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-720896) (589824) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree true (589824) (458752) (65536) (65536) (-720896) (589824) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_36 : checkTwoVarTree true (720896) (425984) (65536) (32768) (-720896) (589824) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨45,72⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_37 : checkTwoVarTree true (720896) (491520) (65536) (32768) (-720896) (589824) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-720896) (589824) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-720896) (589824) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-720896) (589824) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_41 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-589824) (589824) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-655360) (589824) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨57,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨26,33⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 2) .skip))))))) .skip)))
private theorem c_43 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-720896) (720896) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_44 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-589824) (720896) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (589824) (458752) (65536) (65536) (-589824) (720896) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_46 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-589824) (688128) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨45,40⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip)))))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨75,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨87,-94⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨92,-89⟩ ⟨0,0⟩ 3))))))
private theorem c_47 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-589824) (753664) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-589824) (720896) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-589824) (720896) (65536) (65536) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-589824) (720896) (65536) (65536) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitX3 t_43 t_50
private theorem c_51 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-655360) (720896) (131072) (65536) t_51 = true := combine_splitX3 (by decide) c_43 c_50
private def t_52 : TwoVarTree := .splitY3 t_42 t_51
private theorem c_52 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-655360) (655360) (131072) (131072) t_52 = true := combine_splitY3 (by decide) c_42 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_53 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-655360) (589824) (131072) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨200,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨20,13⟩ ⟨34,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 4)))))))
private theorem c_54 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-720896) (720896) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_55 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-589824) (720896) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-655360) (720896) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-655360) (655360) (131072) (131072) t_57 = true := combine_splitY3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨176,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_58 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-655360) (589824) (131072) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,4⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨52,19⟩ ⟨124,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨29,11⟩ ⟨84,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨29,11⟩ ⟨132,0⟩ ⟨0,0⟩ 4) (.leaf ⟨29,11⟩ ⟨116,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-720896) (720896) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨117,-52⟩ ⟨0,0⟩ 6) (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 2)))
private theorem c_60 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-589824) (720896) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-655360) (720896) (131072) (65536) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_58 t_61
private theorem c_62 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-655360) (655360) (131072) (131072) t_62 = true := combine_splitY3 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitX2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-655360) (655360) (131072) (131072) t_63 = true := combine_splitX2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨56,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨101,-78⟩ ⟨0,0⟩ 3)) (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-720896) (589824) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨60,-4⟩ ⟨38,-25⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨32,0⟩ ⟨27,-17⟩ ⟨0,0⟩ 3) (.leaf ⟨60,-4⟩ ⟨40,-25⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨81,46⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨107,-71⟩ ⟨0,0⟩ 5) (.leaf ⟨116,0⟩ ⟨119,-71⟩ ⟨0,0⟩ 1))))
private theorem c_65 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-720896) (589824) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-720896) (589824) (65536) (65536) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_67 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-589824) (589824) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-655360) (589824) (131072) (65536) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨79,86⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨23,27⟩ ⟨96,0⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨128,0⟩ ⟨102,-77⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_69 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-720896) (720896) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨13,6⟩ ⟨212,-48⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨109,-67⟩ ⟨0,0⟩ 7)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨27,-17⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨9,11⟩ ⟨102,4⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨6,7⟩ ⟨204,28⟩ ⟨0,0⟩ 3))))
private theorem c_70 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-720896) (720896) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨29,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨5,10⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.leaf ⟨5,10⟩ ⟨144,16⟩ ⟨0,0⟩ 5))) (.leaf ⟨13,6⟩ ⟨160,-30⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,6⟩ ⟨104,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨28,13⟩ ⟨120,-8⟩ ⟨0,0⟩ 1)))
private theorem c_71 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-720896) (688128) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨53,10⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,12⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨2,3⟩ ⟨51,12⟩ ⟨0,0⟩ 2)))
private theorem c_72 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-720896) (753664) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-720896) (720896) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-720896) (720896) (65536) (65536) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitX2 t_69 t_74
private theorem c_75 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-720896) (720896) (65536) (65536) t_75 = true := combine_splitX2 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨55,47⟩ ⟨48,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨80,0⟩ ⟨104,-83⟩ ⟨0,0⟩ 1) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_76 : checkTwoVarTree true (819200) (409600) (32768) (16384) (-589824) (720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨101,-79⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨31,22⟩ ⟨128,0⟩ ⟨0,0⟩ 7) .skip)) (.splitY2 (.splitY3 (.leaf ⟨17,20⟩ ⟨144,16⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨9,6⟩ ⟨80,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨10,21⟩ ⟨134,16⟩ ⟨0,0⟩ 6)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_77 : checkTwoVarTree true (819200) (442368) (32768) (16384) (-589824) (720896) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-589824) (720896) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨134,0⟩ ⟨117,-66⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨108,-69⟩ ⟨0,0⟩ 3) (.leaf ⟨13,6⟩ ⟨84,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨65,37⟩ ⟨132,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨120,0⟩ ⟨147,-86⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨34,8⟩ ⟨0,0⟩ 3) (.leaf ⟨13,6⟩ ⟨88,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨80,0⟩ ⟨156,-85⟩ ⟨0,0⟩ 2))))
private theorem c_79 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-589824) (720896) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-589824) (720896) (65536) (65536) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_75 t_80
private theorem c_81 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-655360) (720896) (131072) (65536) t_81 = true := combine_splitX3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitY3 t_68 t_81
private theorem c_82 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-655360) (655360) (131072) (131072) t_82 = true := combine_splitY3 (by decide) c_68 c_81
private def t_83 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨97,-83⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨96,-85⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 5)) (.leaf ⟨31,25⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨53,44⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_83 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-720896) (589824) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨72,0⟩ ⟨127,-149⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨38,49⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨78,-101⟩ ⟨0,0⟩ 3)) (.leaf ⟨72,0⟩ ⟨179,-137⟩ ⟨0,0⟩ 6)))
private theorem c_84 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-720896) (589824) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-720896) (589824) (65536) (65536) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨65,38⟩ ⟨122,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨92,-89⟩ ⟨0,0⟩ 6) (.leaf ⟨98,0⟩ ⟨137,-82⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨49,28⟩ ⟨116,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨13,7⟩ ⟨84,0⟩ ⟨0,0⟩ 3) (.leaf ⟨54,31⟩ ⟨130,0⟩ ⟨0,0⟩ 1))))
private theorem c_86 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-720896) (589824) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-720896) (589824) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_88 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-589824) (589824) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-655360) (589824) (131072) (65536) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,7⟩ ⟨62,-8⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨17,19⟩ ⟨152,0⟩ ⟨0,0⟩ 3)) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨32,39⟩ ⟨152,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨44,41⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨84,-97⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨8,7⟩ ⟨112,-28⟩ ⟨0,0⟩ 5)) .skip)))))
private theorem c_90 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-720896) (720896) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨10,7⟩ ⟨77,-14⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨9,15⟩ ⟨81,8⟩ ⟨0,0⟩ 8) (.leaf ⟨19,15⟩ ⟨156,-22⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨9,22⟩ ⟨124,24⟩ ⟨0,0⟩ 6)))))
private theorem c_91 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-753664) (688128) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨26,29⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨16,25⟩ ⟨122,16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨31,28⟩ ⟨162,-18⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨52,4⟩ ⟨166,-163⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨9,7⟩ ⟨78,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨9,7⟩ ⟨82,-16⟩ ⟨0,0⟩ 3)))
private theorem c_92 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-688128) (688128) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-720896) (688128) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,9⟩ ⟨140,-12⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨9,13⟩ ⟨146,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,9⟩ ⟨138,-14⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨150,48⟩ ⟨0,0⟩ 3)))))))
private theorem c_94 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-720896) (753664) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-720896) (720896) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_90 t_95
private theorem c_96 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-720896) (720896) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,9⟩ ⟨160,16⟩ ⟨0,0⟩ 6) (.leaf ⟨4,11⟩ ⟨176,24⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,7⟩ ⟨146,-12⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,7⟩ ⟨108,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨66,0⟩ ⟨0,0⟩ 1)))
private theorem c_97 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-720896) (688128) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨8,9⟩ ⟨188,20⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨200,8⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨200,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨8,9⟩ ⟨176,40⟩ ⟨0,0⟩ 2)))
private theorem c_98 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-720896) (753664) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-720896) (720896) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨176,32⟩ ⟨0,0⟩ 5) (.leaf ⟨13,7⟩ ⟨144,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,7⟩ ⟨88,-4⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨9,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,9⟩ ⟨164,28⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,5⟩ ⟨212,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨8,5⟩ ⟨152,8⟩ ⟨0,0⟩ 2))))
private theorem c_100 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-720896) (720896) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-720896) (720896) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_96 t_101
private theorem c_102 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-720896) (720896) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_96 c_101
private def t_103 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 4)
private theorem c_103 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-589824) (688128) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨14,13⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨102,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨2,5⟩ ⟨36,4⟩ ⟨0,0⟩ 8)) (.splitY3 (.leaf ⟨12,7⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨200,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨12,7⟩ ⟨144,-30⟩ ⟨0,0⟩ 2)))))
private theorem c_104 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-622592) (753664) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.leaf ⟨40,0⟩ ⟨102,-123⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨66,-8⟩ ⟨0,0⟩ 2))
private theorem c_105 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-557056) (753664) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-589824) (753664) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY3 t_103 t_106
private theorem c_107 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-589824) (720896) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨97,-84⟩ ⟨0,0⟩ 4)
private theorem c_108 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-589824) (688128) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨52,8⟩ ⟨180,-169⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨48,4⟩ ⟨167,-186⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨17,19⟩ ⟨132,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨22,36⟩ ⟨218,16⟩ ⟨1,-1⟩ 4))) (.splitY2 (.leaf ⟨5,9⟩ ⟨128,16⟩ ⟨0,0⟩ 6) (.leaf ⟨9,7⟩ ⟨148,-32⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨18,15⟩ ⟨146,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,7⟩ ⟨76,0⟩ ⟨0,0⟩ 2)))
private theorem c_109 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-589824) (753664) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-589824) (720896) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-589824) (720896) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨56,0⟩ ⟨89,-52⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨160,-24⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨88,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨27,16⟩ ⟨82,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨49,28⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨148,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨96,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨27,15⟩ ⟨100,0⟩ ⟨0,0⟩ 1))))
private theorem c_112 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-589824) (720896) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-589824) (720896) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX3 t_102 t_113
private theorem c_114 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-655360) (720896) (131072) (65536) t_114 = true := combine_splitX3 (by decide) c_102 c_113
private def t_115 : TwoVarTree := .splitY3 t_89 t_114
private theorem c_115 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-655360) (655360) (131072) (131072) t_115 = true := combine_splitY3 (by decide) c_89 c_114
private def t_116 : TwoVarTree := .splitY2 t_82 t_115
private theorem c_116 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-655360) (655360) (131072) (131072) t_116 = true := combine_splitY2 (by decide) c_82 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨29,13⟩ ⟨44,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,12⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.splitY2 (.leaf ⟨26,11⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,6⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_117 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-655360) (655360) (131072) (131072) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip)))
private theorem c_118 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-655360) (655360) (131072) (131072) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-655360) (655360) (131072) (131072) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX2 t_116 t_119
private theorem c_120 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-655360) (655360) (131072) (131072) t_120 = true := combine_splitX2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := .splitY2 t_63 t_120
private theorem c_121 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-655360) (655360) (131072) (131072) t_121 = true := combine_splitY2 (by decide) c_63 c_120
private def t_122 : TwoVarTree := .splitX2 t_52 t_121
private theorem c_122 : checkTwoVarTree true (786432) (393216) (262144) (131072) (-655360) (655360) (131072) (131072) t_122 = true := combine_splitX2 (by decide) c_52 c_121
private def t_123 : TwoVarTree := .splitY2 t_33 t_122
private theorem c_123 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-655360) (655360) (131072) (131072) t_123 = true := combine_splitY2 (by decide) c_33 c_122
private def t_124 : TwoVarTree := .splitX3 t_32 t_123
private theorem c_124 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (655360) (262144) (131072) t_124 = true := combine_splitX3 (by decide) c_32 c_123

def s3_tree_157 : TwoVarTree := t_124
theorem s3_cert_157 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (655360) (262144) (131072) s3_tree_157 = true := c_124

end DualSmale
