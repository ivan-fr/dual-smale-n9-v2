import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,52⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨192,84⟩ ⟨2,-1⟩ 2)))
private theorem c_0 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,0⟩ 6) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,10⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,0⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-212992) (925696) (16384) (8192) (-622592) (753664) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨0,2⟩ ⟨212,4⟩ ⟨2,-1⟩ 3)))
private theorem c_3 : checkTwoVarTree true (-212992) (942080) (16384) (8192) (-622592) (753664) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨140,4⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,42⟩ ⟨1,-1⟩ 3)))
private theorem c_6 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨4,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2))
private theorem c_9 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨210,-52⟩ ⟨3,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨140,2⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨7,-3⟩ 4)))
private theorem c_10 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-589824) (753664) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,44⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨0,-1⟩ 3))
private theorem c_13 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨69,0⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨77,4⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,76⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,68⟩ ⟨-1,-4⟩ 5))
private theorem c_14 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-622592) (688128) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,44⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨204,-82⟩ ⟨0,-1⟩ 4))
private theorem c_16 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-557056) (688128) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,-4⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨204,-40⟩ ⟨0,-1⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-16⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,-50⟩ ⟨1,-3⟩ 5))))
private theorem c_18 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨4,-9⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-24⟩ ⟨0,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨168,-32⟩ ⟨-1,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨3,-3⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))))
private theorem c_19 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨0,-1⟩ 3)))
private theorem c_21 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨204,-12⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,2⟩ ⟨204,-82⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,36⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,72⟩ ⟨1,0⟩ 4))
private theorem c_26 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,-2⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨1,-2⟩ 6))
private theorem c_27 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨196,60⟩ ⟨1,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨130,-8⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨184,72⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,86⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,80⟩ ⟨1,-2⟩ 5)))
private theorem c_28 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-622592) (753664) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨0,-1⟩ 5))
private theorem c_30 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-589824) (753664) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY3 t_26 t_31
private theorem c_32 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitY2 t_25 t_32
private theorem c_33 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_25 c_32
private def t_34 : TwoVarTree := .splitX2 t_12 t_33
private theorem c_34 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_12 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,12⟩ ⟨5,-3⟩ 3) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨10,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨4,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 4)))
private theorem c_35 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)))
private theorem c_36 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨1,-2⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨4,-1⟩ 2))))
private theorem c_38 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨204,-38⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-60⟩ ⟨5,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨4,-3⟩ 2)))
private theorem c_39 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-589824) (720896) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY2 t_34 t_41
private theorem c_42 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-589824) (720896) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_34 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨59,7⟩ ⟨0,-2⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨3,-11⟩ 4) (.leaf ⟨0,0⟩ ⟨102,22⟩ ⟨3,-6⟩ 5)) (.leaf ⟨0,0⟩ ⟨172,76⟩ ⟨1,-6⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,22⟩ ⟨1,-5⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,74⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_43 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨5,-11⟩ 5) (.leaf ⟨0,0⟩ ⟨42,0⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨160,8⟩ ⟨3,-11⟩ 3)) (.leaf ⟨0,1⟩ ⟨76,13⟩ ⟨0,-2⟩ 4)))
private theorem c_44 : checkTwoVarTree true (-81920) (925696) (16384) (8192) (-622592) (688128) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨31,1⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-7⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_45 : checkTwoVarTree true (-81920) (942080) (16384) (8192) (-622592) (688128) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-622592) (688128) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨65,-1⟩ ⟨0,0⟩ 8))
private theorem c_48 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-557056) (688128) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨196,84⟩ ⟨5,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨0,-9⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨31,-4⟩ ⟨0,-2⟩ 5) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨58,-9⟩ ⟨0,-4⟩ 3))) (.leaf ⟨0,2⟩ ⟨204,60⟩ ⟨3,-6⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨0,-3⟩ 5)))))
private theorem c_50 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨92,-1⟩ ⟨0,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-8⟩ 7))) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨60,-19⟩ ⟨0,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨144,2⟩ ⟨3,-11⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,84⟩ ⟨3,-9⟩ 4)) .skip))
private theorem c_51 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨1,-4⟩ 7)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (-114688) (925696) (16384) (8192) (-557056) (753664) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨148,80⟩ ⟨1,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))
private theorem c_54 : checkTwoVarTree true (-114688) (942080) (16384) (8192) (-557056) (753664) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-11⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨85,-8⟩ ⟨0,-3⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨81,0⟩ ⟨0,-4⟩ 3))) (.splitX2 (.leaf ⟨0,4⟩ ⟨204,4⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,-2⟩ 3))))
private theorem c_56 : checkTwoVarTree true (-81920) (925696) (16384) (8192) (-557056) (753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨212,-32⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨-1,-6⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_57 : checkTwoVarTree true (-81920) (942080) (16384) (8192) (-557056) (753664) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitX3 t_52 t_59
private theorem c_60 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_52 c_59
private def t_61 : TwoVarTree := .splitY3 t_49 t_60
private theorem c_61 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_49 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-72⟩ ⟨-2,-3⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,56⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-50⟩ ⟨-1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)))
private theorem c_62 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨164,68⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨200,24⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,86⟩ ⟨3,-7⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7))))
private theorem c_63 : checkTwoVarTree true (-114688) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,26⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨54,-2⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,76⟩ ⟨1,-2⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨36,2⟩ ⟨0,-1⟩ 8))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,58⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨72,-7⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨3,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 3))))
private theorem c_64 : checkTwoVarTree true (-81920) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-622592) (753664) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,44⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,40⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨1,-1⟩ 3)))
private theorem c_66 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-589824) (753664) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_62 t_67
private theorem c_68 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitY2 t_61 t_68
private theorem c_69 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨190,-4⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨3,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨33,1⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨2,-11⟩ 3) (.leaf ⟨1,2⟩ ⟨120,-4⟩ ⟨0,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨76,3⟩ ⟨0,-3⟩ 7)))
private theorem c_70 : checkTwoVarTree true (-49152) (925696) (16384) (8192) (-622592) (688128) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨70,7⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨200,-8⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨74,7⟩ ⟨0,-2⟩ 3)))
private theorem c_71 : checkTwoVarTree true (-49152) (942080) (16384) (8192) (-622592) (688128) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨180,20⟩ ⟨3,-8⟩ 2) (.leaf ⟨1,3⟩ ⟨118,-12⟩ ⟨1,-4⟩ 4)) (.leaf ⟨0,2⟩ ⟨212,-8⟩ ⟨0,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨156,16⟩ ⟨3,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨168,8⟩ ⟨2,-8⟩ 3)) (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-5⟩ 3)))
private theorem c_73 : checkTwoVarTree true (-16384) (925696) (16384) (8192) (-622592) (688128) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.leaf ⟨0,2⟩ ⟨162,18⟩ ⟨1,-4⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨202,18⟩ ⟨3,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨36,2⟩ ⟨0,-1⟩ 3)))
private theorem c_74 : checkTwoVarTree true (-16384) (942080) (16384) (8192) (-622592) (688128) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-622592) (688128) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨150,40⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨96,38⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-557056) (688128) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨62,0⟩ ⟨1,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨19,-5⟩ ⟨0,-2⟩ 4)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,18⟩ ⟨3,-11⟩ 2)) .skip) (.leaf ⟨0,2⟩ ⟨192,38⟩ ⟨2,-9⟩ 5))) (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨69,-17⟩ ⟨0,-8⟩ 5)) (.leaf ⟨1,2⟩ ⟨172,22⟩ ⟨3,-10⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨110,20⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨89,-21⟩ ⟨0,-8⟩ 4))))) .skip)
private theorem c_79 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨80,14⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨140,84⟩ ⟨2,-3⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨68,8⟩ ⟨0,-4⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨168,86⟩ ⟨1,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨81,0⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨77,8⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,82⟩ ⟨1,-3⟩ 3))))
private theorem c_80 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨154,20⟩ ⟨-1,-7⟩ 3) (.leaf ⟨0,1⟩ ⟨79,3⟩ ⟨0,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,52⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨146,4⟩ ⟨-1,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨-1,-4⟩ 4))))
private theorem c_81 : checkTwoVarTree true (-16384) (925696) (16384) (8192) (-557056) (753664) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨196,-4⟩ ⟨-2,-7⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨36,7⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨77,4⟩ ⟨0,-4⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,84⟩ ⟨3,-9⟩ 3)))
private theorem c_82 : checkTwoVarTree true (-16384) (942080) (16384) (8192) (-557056) (753664) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX3 t_79 t_84
private theorem c_85 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .splitY3 t_78 t_85
private theorem c_86 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_78 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨68,-4⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨74,11⟩ ⟨0,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨172,-42⟩ ⟨-1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨178,22⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-32⟩ ⟨-1,-3⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨200,-86⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨204,-88⟩ ⟨0,-1⟩ 3)))
private theorem c_87 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨126,-18⟩ ⟨0,-4⟩ 2) (.leaf ⟨1,3⟩ ⟨156,0⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨78,7⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨208,38⟩ ⟨3,-10⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨190,50⟩ ⟨1,-5⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨110,-8⟩ ⟨3,-10⟩ 4) (.leaf ⟨1,3⟩ ⟨218,8⟩ ⟨5,-11⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨1,-7⟩ 3))))
private theorem c_88 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨130,-16⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨174,-34⟩ ⟨-1,-6⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨1,-3⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨69,0⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨1,-3⟩ 3)))))
private theorem c_89 : checkTwoVarTree true (-16384) (958464) (16384) (8192) (-622592) (753664) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-10⟩ 4) (.leaf ⟨0,0⟩ ⟨150,-16⟩ ⟨0,-3⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨144,30⟩ ⟨3,-7⟩ 3))) (.leaf ⟨0,0⟩ ⟨72,18⟩ ⟨1,-3⟩ 4)))
private theorem c_90 : checkTwoVarTree true (-16384) (974848) (16384) (8192) (-622592) (753664) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX2 t_88 t_91
private theorem c_92 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-622592) (753664) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,54⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨176,76⟩ ⟨1,-6⟩ 5)) (.leaf ⟨0,0⟩ ⟨204,70⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨-1,-4⟩ 7)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_93 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-589824) (753664) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_87 t_94
private theorem c_95 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_87 c_94
private def t_96 : TwoVarTree := .splitY2 t_86 t_95
private theorem c_96 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_86 c_95
private def t_97 : TwoVarTree := .splitX2 t_69 t_96
private theorem c_97 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_69 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨152,44⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,8⟩ ⟨3,-2⟩ 3))
private theorem c_98 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-589824) (688128) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨1,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,70⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,66⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,68⟩ ⟨1,0⟩ 3)))
private theorem c_99 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-589824) (753664) (65536) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨1,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨5,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨3,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨5,-3⟩ 4)))
private theorem c_101 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,86⟩ ⟨3,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,70⟩ ⟨3,-1⟩ 4))
private theorem c_103 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-589824) (688128) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨69,-3⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨0,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨156,-36⟩ ⟨-1,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨126,-16⟩ ⟨2,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨71,-6⟩ ⟨0,-2⟩ 2))) (.leaf ⟨0,0⟩ ⟨69,2⟩ ⟨0,-2⟩ 5)))
private theorem c_104 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-622592) (753664) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-74⟩ ⟨1,-1⟩ 3))
private theorem c_105 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-557056) (753664) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-589824) (753664) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY3 t_103 t_106
private theorem c_107 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,60⟩ ⟨3,-2⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨154,54⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨154,62⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,60⟩ ⟨1,0⟩ 3)))
private theorem c_108 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_102 t_109
private theorem c_110 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-589824) (720896) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_102 c_109
private def t_111 : TwoVarTree := .splitY2 t_97 t_110
private theorem c_111 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-589824) (720896) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_97 c_110
private def t_112 : TwoVarTree := .splitX2 t_42 t_111
private theorem c_112 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-589824) (720896) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_42 c_111

def s3_tree_96 : TwoVarTree := t_112
theorem s3_cert_96 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-589824) (720896) (65536) (65536) s3_tree_96 = true := c_112

end DualSmale
