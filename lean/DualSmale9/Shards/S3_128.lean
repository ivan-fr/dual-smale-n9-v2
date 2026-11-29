import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (327680) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_1 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (294912) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,11⟩ ⟨0,-1⟩ ⟨144,-32⟩ 4) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨106,-60⟩ 4) (.leafQ3 4))) (.splitX3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_2 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (294912) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (933888) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_4 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (294912) (966656) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (294912) (966656) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (966656) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (950272) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 4))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_8 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_9 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (966656) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (950272) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (327680) (950272) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (327680) (950272) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (327680) (950272) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,11⟩ ⟨0,-1⟩ ⟨156,-26⟩ 5) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨2,-7⟩ ⟨128,48⟩ 4)))) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨3,-7⟩ ⟨134,60⟩ 6) (.leaf ⟨1,13⟩ ⟨0,-1⟩ ⟨176,-56⟩ 3)) (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨150,-62⟩ 3)))) .skip)
private theorem c_14 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (294912) (933888) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 4)) (.leafQ3 5))) .skip)
private theorem c_15 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (294912) (966656) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (294912) (950272) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 5) (.leafQ3 3))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip))
private theorem c_17 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (360448) (950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (327680) (950272) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (327680) (950272) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (327680) (950272) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (327680) (1015808) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4))) .skip)
private theorem c_22 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (294912) (1015808) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.leafQ3 3))) .skip)
private theorem c_23 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (360448) (1015808) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (327680) (1015808) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (327680) (1015808) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 3))) .skip) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) .skip) .skip)))
private theorem c_26 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (327680) (1015808) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (327680) (1015808) (65536) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (327680) (983040) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (458752) (950272) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_30 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (966656) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (950272) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨218,-24⟩ 7) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 4))) .skip)
private theorem c_33 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (458752) (950272) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (458752) (950272) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 7)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) .skip)))
private theorem c_36 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (458752) (950272) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (458752) (950272) (65536) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (458752) (1015808) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (458752) (983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_28 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (393216) (983040) (131072) (65536) t_40 = true := combine_splitX3 (by decide) c_28 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)))
private theorem c_41 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (294912) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)))
private theorem c_42 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (327680) (950272) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (327680) (950272) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (327680) (950272) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_46 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (294912) (933888) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨1,-3⟩ ⟨212,-86⟩ 3) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.leaf ⟨0,1⟩ ⟨4,-5⟩ ⟨140,74⟩ 6) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨5,-7⟩ ⟨144,72⟩ 4)))) (.splitY3 (.splitY2 (.leaf ⟨0,3⟩ ⟨0,-3⟩ ⟨218,-32⟩ 7) (.leaf ⟨0,5⟩ ⟨0,-3⟩ ⟨218,-48⟩ 5)) (.leafQ3 5)))
private theorem c_47 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (294912) (933888) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 3))
private theorem c_48 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (294912) (933888) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (294912) (933888) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (933888) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 4)) (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_51 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (950272) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_53 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (360448) (933888) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨212,-72⟩ 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_54 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (360448) (933888) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (933888) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_56 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (966656) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (327680) (950272) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.leafQ3 5) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_59 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)))
private theorem c_60 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (950272) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (327680) (950272) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (327680) (950272) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitY2 t_45 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (950272) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_45 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) .skip) .skip)
private theorem c_64 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (327680) (1015808) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) .skip) (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 5) (.leafQ3 2))) .skip))
private theorem c_65 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (327680) (1015808) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) .skip)
private theorem c_66 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (327680) (1015808) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (327680) (1015808) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (1015808) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY3 t_63 t_68
private theorem c_69 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (983040) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip)) .skip) .skip) .skip)
private theorem c_70 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (458752) (950272) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_71 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (950272) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_72 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (458752) (950272) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) .skip)
private theorem c_74 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (458752) (950272) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (458752) (950272) (65536) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (950272) (65536) (32768) t_76 = true := combine_splitY2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (1015808) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (983040) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX3 t_69 t_78
private theorem c_79 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (393216) (983040) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_69 c_78
private def t_80 : TwoVarTree := .splitX2 t_40 t_79
private theorem c_80 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (393216) (983040) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_40 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (393216) (983040) (131072) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨6,-5⟩ ⟨154,58⟩ 3) (.splitY2 (.leaf ⟨0,2⟩ ⟨3,-4⟩ ⟨146,10⟩ 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 6)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨212,-50⟩ 4)) (.leafQ3 5))) .skip))
private theorem c_82 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (294912) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨216,-20⟩ 3)) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip))
private theorem c_83 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (360448) (950272) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (327680) (950272) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4))
private theorem c_85 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (294912) (933888) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨5,-10⟩ ⟨212,-36⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨6,-9⟩ ⟨212,-24⟩ 5)) (.splitY3 (.leaf ⟨2,3⟩ ⟨3,-14⟩ ⟨204,-56⟩ 3) (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨200,-52⟩ 5))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_86 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (294912) (933888) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (933888) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 2)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨5,-7⟩ ⟨180,-8⟩ 4) (.leafQ3 3)) (.leafQ3 5)) (.leafQ3 5)))
private theorem c_88 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (966656) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (950272) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨1,-3⟩ ⟨122,-22⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-6⟩ ⟨148,-84⟩ 3)) (.leafQ3 8)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_90 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (933888) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_91 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (966656) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (950272) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (327680) (950272) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitX2 t_84 t_93
private theorem c_94 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (327680) (950272) (65536) (32768) t_94 = true := combine_splitX2 (by decide) c_84 c_93
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (327680) (950272) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (327680) (950272) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) .skip) .skip))
private theorem c_97 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (327680) (1015808) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) .skip) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leafQ3 2))) .skip))
private theorem c_98 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (327680) (1015808) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (327680) (1015808) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .skip
private theorem c_100 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (327680) (1015808) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (327680) (1015808) (65536) (32768) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (327680) (983040) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) .skip))
private theorem c_103 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (458752) (950272) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leafQ3 2))))
private theorem c_104 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (950272) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leafQ3 2))) .skip)
private theorem c_105 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (950272) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (458752) (950272) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX2 t_103 t_106
private theorem c_107 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (458752) (950272) (65536) (32768) t_107 = true := combine_splitX2 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (458752) (950272) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (458752) (950272) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .skip
private theorem c_110 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (458752) (1015808) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (458752) (983040) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX3 t_102 t_111
private theorem c_112 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (393216) (983040) (131072) (65536) t_112 = true := combine_splitX3 (by decide) c_102 c_111
private def t_113 : TwoVarTree := .splitX2 t_81 t_112
private theorem c_113 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (393216) (983040) (131072) (65536) t_113 = true := combine_splitX2 (by decide) c_81 c_112
private def t_114 : TwoVarTree := .splitY2 t_80 t_113
private theorem c_114 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (393216) (983040) (131072) (65536) t_114 = true := combine_splitY2 (by decide) c_80 c_113

def s3_tree_128 : TwoVarTree := t_114
theorem s3_cert_128 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (393216) (983040) (131072) (65536) s3_tree_128 = true := c_114

end DualSmale
