import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)
private theorem c_0 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-753664) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 3)) (.leafQ3 3)) (.leafQ3 5))
private theorem c_1 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-753664) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨176,8⟩ ⟨14,-5⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨148,32⟩ ⟨1,-1⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨212,-48⟩ ⟨3,-2⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-753664) (671744) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-753664) (671744) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-753664) (671744) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.leafQ3 4) .skip)
private theorem c_5 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-753664) (704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨108,8⟩ ⟨14,-5⟩ 2) .skip)) .skip) (.splitY3 (.splitY2 (.leafQ3 8) (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨14,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨10,-3⟩ 3))))))
private theorem c_6 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-753664) (704512) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-753664) (704512) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-753664) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX2 (.leafQ3 4) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.leafQ3 4)) (.leafQ3 6)))
private theorem c_9 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-688128) (671744) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.splitX3 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨14,-5⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,1⟩ ⟨144,-52⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2))))
private theorem c_10 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-688128) (671744) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-688128) (671744) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 3))) (.splitX2 (.leafQ3 4) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4)) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_12 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-688128) (704512) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-688128) (688128) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨3,-3⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-48⟩ ⟨5,-4⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 3)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-60⟩ ⟨1,-2⟩ 3)) .skip)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-7⟩ 3) .skip)) .skip))) .skip)))
private theorem c_15 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-753664) (688128) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨3,-2⟩ 6) .skip)) .skip)) .skip)
private theorem c_16 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-688128) (671744) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-44⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_17 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-688128) (671744) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨144,-48⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨150,40⟩ ⟨5,-1⟩ 3)))
private theorem c_18 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-688128) (671744) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-688128) (671744) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) .skip)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨1,-2⟩ 3))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨0,-1⟩ 3)))))
private theorem c_20 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-688128) (671744) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-12⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-688128) (671744) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-688128) (671744) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-688128) (671744) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-688128) (671744) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-688128) (704512) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨10,-3⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 2))) (.splitX2 (.leafQ3 3) .skip))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨148,12⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,6⟩ ⟨3,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨212,-12⟩ ⟨3,-3⟩ 4))))
private theorem c_26 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-688128) (704512) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨3,-3⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-3⟩ 2))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,0⟩ 4)))))
private theorem c_27 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-688128) (704512) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-688128) (704512) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-688128) (704512) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-688128) (688128) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX3 t_15 t_30
private theorem c_31 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_15 c_30
private def t_32 : TwoVarTree := .splitX2 t_14 t_31
private theorem c_32 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-720896) (688128) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_14 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 .skip (.splitY3 (.leafQ3 4) .skip)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_33 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-753664) (753664) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 7))))
private theorem c_34 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-688128) (753664) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨2,-1⟩ 4) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨14,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨3,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 6))) .skip)))) .skip))
private theorem c_36 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-720896) (753664) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_32 t_37
private theorem c_38 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-720896) (720896) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_32 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,2⟩ ⟨200,-14⟩ ⟨11,-5⟩ 2)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_39 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-622592) (671744) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 6)) (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_40 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-622592) (704512) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-622592) (688128) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨62,-32⟩ ⟨0,0⟩ 4))))
private theorem c_42 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-557056) (688128) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨208,-24⟩ ⟨4,-3⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_44 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-622592) (671744) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨200,-14⟩ ⟨10,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 8)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 5))
private theorem c_45 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-622592) (671744) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨148,58⟩ ⟨3,-1⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,-1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨4,-1⟩ 3)))
private theorem c_46 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-622592) (671744) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-622592) (671744) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-622592) (671744) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip) (.splitY3 (.leafQ3 6) (.leafQ3 4))) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_49 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-622592) (704512) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 5) (.leafQ3 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨176,-8⟩ ⟨10,-5⟩ 3)))
private theorem c_50 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-622592) (704512) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-2⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 3))))
private theorem c_51 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-622592) (704512) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨150,32⟩ ⟨5,-1⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨148,58⟩ ⟨1,-1⟩ 3)))
private theorem c_52 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-622592) (704512) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-622592) (704512) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-622592) (704512) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-622592) (704512) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY3 t_48 t_55
private theorem c_56 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-622592) (688128) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_57 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-557056) (688128) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 3) (.splitX3 (.leafQ3 5) (.leafQ3 3))) (.leaf ⟨0,2⟩ ⟨204,-22⟩ ⟨1,-1⟩ 3))
private theorem c_58 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,2⟩ ⟨200,-22⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨184,-50⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-557056) (688128) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-557056) (688128) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitX3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .splitX2 t_43 t_62
private theorem c_63 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-589824) (688128) (65536) (32768) t_63 = true := combine_splitX2 (by decide) c_43 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 5))) (.splitY2 (.leafQ3 4) (.leafQ3 6)))
private theorem c_64 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 7)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_65 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip)
private theorem c_67 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-622592) (737280) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2))) (.splitY2 (.leafQ3 3) (.leafQ3 6))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_68 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-622592) (737280) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨2,-1⟩ 2)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3))) .skip)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨6,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))
private theorem c_69 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-622592) (737280) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-622592) (737280) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-622592) (737280) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨8,-3⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))))))
private theorem c_72 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-622592) (770048) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_74 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-557056) (737280) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 2))
private theorem c_75 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨204,-26⟩ ⟨4,-3⟩ 4)) (.splitX2 (.leafQ3 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 2)))) (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2)) (.leafQ3 8)))
private theorem c_76 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨11,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨10,-5⟩ 5))
private theorem c_77 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-557056) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-557056) (737280) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitY2 t_74 t_79
private theorem c_80 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-557056) (737280) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitX2 (.leafQ3 4) .skip)
private theorem c_81 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-557056) (770048) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.leafQ3 8)
private theorem c_82 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨10,-3⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 6)))) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.leafQ3 4)))
private theorem c_83 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-557056) (770048) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-557056) (770048) (32768) (16384) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY3 t_80 t_85
private theorem c_86 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .splitX3 t_73 t_86
private theorem c_87 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_73 c_86
private def t_88 : TwoVarTree := .splitX2 t_66 t_87
private theorem c_88 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-589824) (753664) (65536) (32768) t_88 = true := combine_splitX2 (by decide) c_66 c_87
private def t_89 : TwoVarTree := .splitY3 t_63 t_88
private theorem c_89 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-589824) (720896) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_63 c_88
private def t_90 : TwoVarTree := .splitX3 t_38 t_89
private theorem c_90 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-655360) (720896) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_38 c_89

def s3_tree_89 : TwoVarTree := t_90
theorem s3_cert_89 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-655360) (720896) (131072) (65536) s3_tree_89 = true := c_90

end DualSmale
