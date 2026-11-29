import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨104,8⟩ ⟨-1,2⟩ ⟨0,-1⟩ 3) (.leafQ3 3)) (.splitY2 (.leaf ⟨104,8⟩ ⟨-1,2⟩ ⟨0,-1⟩ 4) (.leafQ3 3))) (.leaf ⟨106,0⟩ ⟨-1,2⟩ ⟨0,-1⟩ 7)) .skip)
private theorem c_1 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-851968) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 5))) (.splitX3 .skip (.leafQ3 3)))
private theorem c_2 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-851968) (557056) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (557056) (65536) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leafQ3 3)) .skip)
private theorem c_4 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-884736) (622592) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip)))
private theorem c_5 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-819200) (622592) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-851968) (622592) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-851968) (622592) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-851968) (622592) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 6) (.leafQ3 7))) .skip)
private theorem c_9 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-851968) (622592) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (622592) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_3 t_10
private theorem c_11 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-851968) (589824) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_3 c_10
private def t_12 : TwoVarTree := .splitX3 t_0 t_11
private theorem c_12 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-917504) (589824) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-917504) (589824) (131072) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-917504) (589824) (131072) (65536) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-983040) (589824) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 .skip (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-851968) (557056) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitX3 (.leafQ3 2) (.leafQ3 4)))
private theorem c_17 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-851968) (557056) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (557056) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 .skip (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 4)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_19 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (622592) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-851968) (589824) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_15 t_20
private theorem c_21 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-917504) (589824) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip)) .skip))
private theorem c_22 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-917504) (589824) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-917504) (589824) (131072) (65536) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_14 t_23
private theorem c_24 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (589824) (131072) (65536) t_24 = true := combine_splitY2 (by decide) c_14 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨128,10⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leafQ3 3)) (.leafQ3 6)) .skip))) .skip) (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 7) (.leafQ3 5))) .skip)) .skip)) .skip) (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.splitX3 .skip (.leafQ3 2)))) .skip)) .skip))
private theorem c_25 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (720896) (131072) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-917504) (655360) (131072) (131072) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_27 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (557056) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨74,4⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨152,-16⟩ ⟨-1,2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_28 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-720896) (622592) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leafQ3 4) (.leafQ3 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-720896) (622592) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (622592) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_27 t_30
private theorem c_31 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (589824) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_32 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-655360) (589824) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-655360) (589824) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-655360) (589824) (131072) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_36 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-720896) (557056) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,3⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_37 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-720896) (557056) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (557056) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_39 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-720896) (622592) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 .skip (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_40 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-720896) (622592) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)))
private theorem c_41 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-720896) (622592) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-720896) (622592) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (622592) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (589824) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (589824) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-655360) (589824) (131072) (65536) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitX2 (.leaf ⟨62,-2⟩ ⟨-1,1⟩ ⟨0,0⟩ 6) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_47 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-655360) (589824) (131072) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-655360) (589824) (131072) (65536) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_35 t_48
private theorem c_49 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-655360) (589824) (131072) (65536) t_49 = true := combine_splitY2 (by decide) c_35 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨60,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨100,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨56,-24⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨122,-4⟩ ⟨-1,2⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_50 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-753664) (688128) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.leaf ⟨72,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 4)
private theorem c_51 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-688128) (688128) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-720896) (688128) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))
private theorem c_53 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-720896) (688128) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-720896) (688128) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 6)) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.leafQ3 2)))
private theorem c_55 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-753664) (671744) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 2)))
private theorem c_56 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-753664) (704512) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-753664) (688128) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leafQ3 5))))
private theorem c_58 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-688128) (688128) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-720896) (688128) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.splitY2 .skip (.leafQ3 3))))
private theorem c_60 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-720896) (688128) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-720896) (688128) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (688128) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.splitY2 (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨94,8⟩ ⟨-1,2⟩ ⟨-1,-2⟩ 3)))) .skip)
private theorem c_63 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-753664) (753664) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leafQ3 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) (.splitY3 (.leafQ3 4) (.leafQ3 4)))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨14,-19⟩ ⟨68,8⟩ 4) .skip) (.leafQ3 4)))) .skip)
private theorem c_64 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-753664) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-753664) (753664) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨62,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨104,28⟩ ⟨-1,1⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) (.leaf ⟨60,-24⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨44,-2⟩ ⟨0,1⟩ ⟨-1,-1⟩ 2))))
private theorem c_66 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-688128) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨90,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 8)) (.leaf ⟨62,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 6)) .skip)
private theorem c_67 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-688128) (770048) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨120,10⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,16⟩ ⟨65,180⟩ 3) (.leaf ⟨0,0⟩ ⟨25,-56⟩ ⟨128,-20⟩ 3)) (.leafQ3 2))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨23,-57⟩ ⟨146,-16⟩ 6) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨25,-36⟩ ⟨112,4⟩ 4) .skip)))
private theorem c_68 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-704512) (770048) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.leaf ⟨128,2⟩ ⟨-2,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨126,-8⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.leaf ⟨56,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨19,-58⟩ ⟨124,-20⟩ 3) (.leaf ⟨0,0⟩ ⟨31,-58⟩ ⟨122,4⟩ 3)) (.leafQ3 8))))
private theorem c_69 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-671744) (770048) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-688128) (770048) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-688128) (770048) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-688128) (770048) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-688128) (770048) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitY3 t_66 t_73
private theorem c_74 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-688128) (753664) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitX3 t_65 t_74
private theorem c_75 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-720896) (753664) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_65 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-720896) (753664) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-720896) (753664) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 4)) .skip) (.leafQ3 6)) (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.leafQ3 4)))
private theorem c_78 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-753664) (753664) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,2⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨17,-30⟩ ⟨70,-4⟩ 7) (.leafQ3 2)) (.leafQ3 3))) (.splitY2 (.leaf ⟨128,-8⟩ ⟨-1,2⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨24,-43⟩ ⟨64,0⟩ 5) (.leafQ3 4))))
private theorem c_79 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-688128) (737280) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 4))
private theorem c_80 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-688128) (737280) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-688128) (737280) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨55,-83⟩ ⟨128,0⟩ 3) (.leafQ3 3)) (.leafQ3 4))) (.leafQ3 4))
private theorem c_82 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-688128) (737280) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-688128) (737280) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 5))
private theorem c_84 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-704512) (770048) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨33,59⟩ 3) (.leaf ⟨0,0⟩ ⟨35,-57⟩ ⟨128,6⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-63⟩ ⟨152,-4⟩ 6) (.leafQ3 2))))
private theorem c_85 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-671744) (770048) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-688128) (770048) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX3 .skip (.leafQ3 3))
private theorem c_87 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-688128) (770048) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-688128) (770048) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 6) (.leafQ3 4))) (.leafQ3 3))
private theorem c_89 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-688128) (770048) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-688128) (770048) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_83 t_90
private theorem c_91 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-688128) (753664) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_83 c_90
private def t_92 : TwoVarTree := .splitX3 t_78 t_91
private theorem c_92 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-720896) (753664) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_78 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-720896) (753664) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-720896) (753664) (65536) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_77 t_94
private theorem c_95 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (753664) (65536) (32768) t_95 = true := combine_splitY2 (by decide) c_77 c_94
private def t_96 : TwoVarTree := .splitY3 t_62 t_95
private theorem c_96 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (720896) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_62 c_95
private def t_97 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_97 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (688128) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨120,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨62,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨72,-8⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,44⟩ ⟨-1,0⟩ ⟨0,-1⟩ 2))) (.splitX3 .skip (.leaf ⟨112,-56⟩ ⟨1,1⟩ ⟨-2,-1⟩ 3)))
private theorem c_98 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-589824) (753664) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_99 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (737280) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.leaf ⟨124,-8⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.leaf ⟨116,-48⟩ ⟨1,2⟩ ⟨-2,0⟩ 3))
private theorem c_100 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-622592) (770048) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨20,-39⟩ ⟨64,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-14⟩ ⟨108,119⟩ 3)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨39,-76⟩ ⟨128,-24⟩ 6) (.leafQ3 3)))
private theorem c_101 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-638976) (770048) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨65,-77⟩ ⟨128,8⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨57,-66⟩ ⟨144,16⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-2⟩ ⟨108,153⟩ 4))))
private theorem c_102 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-606208) (770048) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-622592) (770048) (32768) (16384) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_104 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-622592) (770048) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-622592) (770048) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_100 t_105
private theorem c_106 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (770048) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_100 c_105
private def t_107 : TwoVarTree := .splitY3 t_99 t_106
private theorem c_107 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (753664) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_99 c_106
private def t_108 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_108 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (753664) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-589824) (753664) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) .skip) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_110 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-589824) (753664) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-589824) (753664) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY2 t_98 t_111
private theorem c_112 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (753664) (65536) (32768) t_112 = true := combine_splitY2 (by decide) c_98 c_111
private def t_113 : TwoVarTree := .splitY3 t_97 t_112
private theorem c_113 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (720896) (65536) (65536) t_113 = true := combine_splitY3 (by decide) c_97 c_112
private def t_114 : TwoVarTree := .splitX3 t_96 t_113
private theorem c_114 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-655360) (720896) (131072) (65536) t_114 = true := combine_splitX3 (by decide) c_96 c_113
private def t_115 : TwoVarTree := .skip
private theorem c_115 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-655360) (720896) (131072) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-655360) (720896) (131072) (65536) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.leafQ3 4) (.leafQ3 4))
private theorem c_117 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-753664) (688128) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 2)))
private theorem c_118 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-688128) (671744) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.leafQ3 7))
private theorem c_119 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-688128) (704512) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-688128) (688128) (32768) (32768) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX3 t_117 t_120
private theorem c_121 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-720896) (688128) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_117 c_120
private def t_122 : TwoVarTree := (.splitX3 (.leafQ3 2) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_122 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-720896) (688128) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-720896) (688128) (65536) (32768) t_123 = true := combine_splitX2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 .skip (.leafQ3 2)))) (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_124 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-720896) (688128) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (688128) (65536) (32768) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY3 (.leafQ3 3) (.leafQ3 3))
private theorem c_126 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-753664) (753664) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.leafQ3 5)) (.splitY2 (.splitX2 (.leafQ3 8) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_127 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-688128) (753664) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-720896) (753664) (65536) (32768) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitX3 .skip (.leafQ3 4))
private theorem c_129 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-720896) (753664) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-720896) (753664) (65536) (32768) t_130 = true := combine_splitX2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_131 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-720896) (753664) (65536) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (753664) (65536) (32768) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitY3 t_125 t_132
private theorem c_133 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-720896) (720896) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_125 c_132
private def t_134 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨62,-2⟩ ⟨-1,1⟩ ⟨0,0⟩ 6)))
private theorem c_134 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (688128) (65536) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨116,129⟩ 4)) (.leaf ⟨0,0⟩ ⟨65,-58⟩ ⟨144,4⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨110,-83⟩ ⟨152,0⟩ 4) (.leaf ⟨0,0⟩ ⟨102,-77⟩ ⟨128,0⟩ 3)) (.leafQ3 4)))
private theorem c_135 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (737280) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨63,-50⟩ ⟨144,24⟩ 4)))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_136 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-622592) (770048) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨112,105⟩ 8) (.leaf ⟨0,0⟩ ⟨75,-58⟩ ⟨154,0⟩ 4))) (.leafQ3 3))
private theorem c_137 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-622592) (770048) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (770048) (32768) (16384) t_138 = true := combine_splitY2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitY3 t_135 t_138
private theorem c_139 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-622592) (753664) (32768) (32768) t_139 = true := combine_splitY3 (by decide) c_135 c_138
private def t_140 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_140 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-557056) (753664) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-589824) (753664) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_142 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-589824) (753664) (65536) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX2 t_141 t_142
private theorem c_143 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-589824) (753664) (65536) (32768) t_143 = true := combine_splitX2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 .skip (.leafQ3 2))) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.leafQ3 6))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 2) (.leafQ3 4)))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_144 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-589824) (753664) (65536) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leaf ⟨62,-1⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_145 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-589824) (753664) (65536) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX2 t_144 t_145
private theorem c_146 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-589824) (753664) (65536) (32768) t_146 = true := combine_splitX2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitY2 t_143 t_146
private theorem c_147 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (753664) (65536) (32768) t_147 = true := combine_splitY2 (by decide) c_143 c_146
private def t_148 : TwoVarTree := .splitY3 t_134 t_147
private theorem c_148 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-589824) (720896) (65536) (65536) t_148 = true := combine_splitY3 (by decide) c_134 c_147
private def t_149 : TwoVarTree := .splitX3 t_133 t_148
private theorem c_149 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-655360) (720896) (131072) (65536) t_149 = true := combine_splitX3 (by decide) c_133 c_148
private def t_150 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) .skip) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))) .skip))))
private theorem c_150 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-655360) (720896) (131072) (65536) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitX2 t_149 t_150
private theorem c_151 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-655360) (720896) (131072) (65536) t_151 = true := combine_splitX2 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY2 t_116 t_151
private theorem c_152 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-655360) (720896) (131072) (65536) t_152 = true := combine_splitY2 (by decide) c_116 c_151
private def t_153 : TwoVarTree := .splitY3 t_49 t_152
private theorem c_153 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-655360) (655360) (131072) (131072) t_153 = true := combine_splitY3 (by decide) c_49 c_152
private def t_154 : TwoVarTree := .splitX3 t_26 t_153
private theorem c_154 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-786432) (655360) (262144) (131072) t_154 = true := combine_splitX3 (by decide) c_26 c_153

def s3_tree_1 : TwoVarTree := t_154
theorem s3_cert_1 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-786432) (655360) (262144) (131072) s3_tree_1 = true := c_154

end DualSmale
