import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 3))))) (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leafQ3 6) (.leafQ3 4)))) (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 3))))))
private theorem c_0 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 3)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.leafQ3 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-851968) (-491520) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_2 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-851968) (-491520) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_3 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-884736) (-491520) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨146,6⟩ ⟨41,-70⟩ ⟨0,0⟩ 3)) (.leaf ⟨84,117⟩ ⟨128,-8⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 7) (.leaf ⟨128,0⟩ ⟨67,-95⟩ ⟨0,0⟩ 3))))
private theorem c_4 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-491520) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-851968) (-491520) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-851968) (-491520) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-491520) (65536) (32768) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_8 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-851968) (-425984) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_9 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-851968) (-425984) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-425984) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_7 t_10
private theorem c_11 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-458752) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX3 t_0 t_11
private theorem c_12 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-458752) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨86,-95⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leafQ3 6))))
private theorem c_13 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-983040) (-491520) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_14 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-983040) (-425984) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-983040) (-458752) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨66,0⟩ ⟨28,-27⟩ ⟨0,0⟩ 5))
private theorem c_16 : checkTwoVarTree false (851968) (557056) (65536) (32768) (-851968) (-491520) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨70,0⟩ ⟨23,-31⟩ ⟨0,0⟩ 4)) (.leaf ⟨97,101⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨89,142⟩ ⟨96,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨87,102⟩ ⟨128,12⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_17 : checkTwoVarTree false (851968) (622592) (65536) (32768) (-851968) (-491520) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-851968) (-491520) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 5) (.leaf ⟨94,87⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨22,-19⟩ ⟨0,0⟩ 2))
private theorem c_19 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-851968) (-425984) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-851968) (-458752) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_15 t_20
private theorem c_21 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-917504) (-458752) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree false (983040) (589824) (65536) (65536) (-917504) (-458752) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-917504) (-458752) (131072) (65536) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.leafQ3 4) .skip))) (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-983040) (-458752) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.leafQ3 8) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨76,-103⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_25 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-851968) (-458752) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-917504) (-458752) (131072) (65536) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree false (983040) (720896) (65536) (65536) (-917504) (-458752) (131072) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-917504) (-458752) (131072) (65536) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_23 t_28
private theorem c_29 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-917504) (-458752) (131072) (65536) t_29 = true := combine_splitY2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitX2 t_12 t_29
private theorem c_30 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-917504) (-458752) (131072) (65536) t_30 = true := combine_splitX2 (by decide) c_12 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 3)))) .skip)
private theorem c_31 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-491520) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 3) (.leafQ3 4)))) (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 4)))) .skip)
private theorem c_32 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-425984) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-458752) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 7)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))))
private theorem c_34 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-851968) (-491520) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leafQ3 5)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip)))
private theorem c_35 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-851968) (-491520) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-491520) (65536) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-851968) (-491520) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-491520) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leafQ3 7))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.splitX2 (.leaf ⟨59,111⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) .skip))) .skip)
private theorem c_39 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-425984) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-458752) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_33 t_40
private theorem c_41 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) t_41 = true := combine_splitX3 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree false (917504) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (786432) (917504) (262144) (131072) (-917504) (-458752) (131072) (65536) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_30 t_43
private theorem c_44 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-917504) (-458752) (131072) (65536) t_44 = true := combine_splitY2 (by decide) c_30 c_43
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_45 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-983040) (-360448) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 3) (.leafQ3 5)))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_46 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-983040) (-360448) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-360448) (65536) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 .skip (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 5))))
private theorem c_48 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-983040) (-294912) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leafQ3 4)))) (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.leafQ3 6)))))
private theorem c_49 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-983040) (-294912) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leafQ3 7))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_50 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-983040) (-294912) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-983040) (-294912) (65536) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_48 t_51
private theorem c_52 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-294912) (65536) (32768) t_52 = true := combine_splitY2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY3 t_47 t_52
private theorem c_53 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-327680) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_54 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-851968) (-360448) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_55 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-851968) (-360448) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-360448) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_57 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-294912) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-327680) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_53 t_58
private theorem c_59 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-327680) (131072) (65536) t_59 = true := combine_splitX3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 4))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip))
private theorem c_60 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-983040) (-360448) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 4))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 6)) (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) .skip))) .skip))
private theorem c_61 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-983040) (-294912) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-983040) (-327680) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_63 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-851968) (-327680) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leafQ3 4)) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨58,63⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) .skip) .skip)) (.splitY2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 6)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip)) .skip)) .skip)
private theorem c_64 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-851968) (-327680) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-851968) (-327680) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-917504) (-327680) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitX2 t_59 t_66
private theorem c_67 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-917504) (-327680) (131072) (65536) t_67 = true := combine_splitX2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 6)) (.splitY2 (.leafQ3 6) (.splitX2 (.leafQ3 5) (.leafQ3 4))))
private theorem c_68 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5))))
private theorem c_69 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-950272) (-360448) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-983040) (-360448) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 5) .skip)))
private theorem c_71 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-983040) (-360448) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-983040) (-360448) (65536) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-983040) (-360448) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-360448) (65536) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 3)))) (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 3))) (.splitX2 (.splitX3 .skip (.leafQ3 5)) (.splitX3 .skip (.leafQ3 4)))))
private theorem c_75 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 6)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_76 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-950272) (-311296) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_77 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-950272) (-278528) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leaf ⟨1,19⟩ ⟨32,6⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨16,73⟩ ⟨128,12⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_78 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-950272) (-278528) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-950272) (-278528) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_76 t_79
private theorem c_80 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-950272) (-294912) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitX3 t_75 t_80
private theorem c_81 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-983040) (-294912) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 7) .skip) (.splitY2 (.splitX2 (.leafQ3 5) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) .skip)))
private theorem c_82 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-983040) (-294912) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-983040) (-294912) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-983040) (-294912) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-294912) (65536) (32768) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_74 t_85
private theorem c_86 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-327680) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_74 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 5) (.leafQ3 4)))
private theorem c_87 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-884736) (-376832) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 7) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨12,59⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 2)))
private theorem c_88 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-884736) (-344064) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-884736) (-360448) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_90 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-360448) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-851968) (-360448) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)) (.splitY2 (.splitX2 (.splitY3 (.leafQ3 3) (.leafQ3 4)) .skip) .skip))
private theorem c_92 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-851968) (-360448) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-360448) (65536) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨26,-81⟩ ⟨0,0⟩ 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨64,0⟩ ⟨25,-59⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨140,0⟩ ⟨27,-79⟩ ⟨0,0⟩ 3) (.leaf ⟨20,73⟩ ⟨64,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 6)))
private theorem c_94 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-884736) (-294912) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨23,-60⟩ ⟨0,0⟩ 2))
private theorem c_95 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-884736) (-294912) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-884736) (-294912) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_97 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-294912) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-851968) (-294912) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 2) .skip) .skip)
private theorem c_99 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-851968) (-294912) (65536) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-294912) (65536) (32768) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY3 t_93 t_100
private theorem c_101 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-327680) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_93 c_100
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-851968) (-327680) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_86 t_103
private theorem c_104 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-917504) (-327680) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_86 c_103
private def t_105 : TwoVarTree := .skip
private theorem c_105 : checkTwoVarTree false (917504) (917504) (131072) (131072) (-917504) (-327680) (131072) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree false (786432) (917504) (262144) (131072) (-917504) (-327680) (131072) (65536) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_67 t_106
private theorem c_107 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-917504) (-327680) (131072) (65536) t_107 = true := combine_splitY2 (by decide) c_67 c_106
private def t_108 : TwoVarTree := .splitY3 t_44 t_107
private theorem c_108 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-917504) (-393216) (131072) (131072) t_108 = true := combine_splitY3 (by decide) c_44 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) .skip)))
private theorem c_109 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-655360) (-393216) (131072) (131072) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)) .skip) .skip)
private theorem c_110 : checkTwoVarTree false (786432) (917504) (262144) (131072) (-655360) (-393216) (131072) (131072) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-655360) (-393216) (131072) (131072) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX3 t_108 t_111
private theorem c_112 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-786432) (-393216) (262144) (131072) t_112 = true := combine_splitX3 (by decide) c_108 c_111

def s2_tree_111 : TwoVarTree := t_112
theorem s2_cert_111 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-786432) (-393216) (262144) (131072) s2_tree_111 = true := c_112

end DualSmale
