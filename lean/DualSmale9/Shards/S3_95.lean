import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-622592) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨5,-6⟩ 4) .skip))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨1,-3⟩ 6) (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))))
private theorem c_1 : checkTwoVarTree true (-245760) (868352) (16384) (16384) (-622592) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,56⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨184,8⟩ ⟨2,-7⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,8⟩ ⟨1,-1⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (-212992) (868352) (16384) (16384) (-622592) (688128) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-622592) (688128) (32768) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,56⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨3,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,-68⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨196,-76⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-40⟩ ⟨0,-1⟩ 4)))
private theorem c_4 : checkTwoVarTree true (-245760) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨136,76⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,-5⟩ 4) .skip) (.leaf ⟨0,2⟩ ⟨204,28⟩ ⟨1,-2⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,60⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8))))
private theorem c_5 : checkTwoVarTree true (-212992) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-229376) (901120) (32768) (16384) (-622592) (688128) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨0,-1⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)) .skip)) .skip)))
private theorem c_8 : checkTwoVarTree true (-163840) (868352) (32768) (16384) (-622592) (688128) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨198,0⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-15⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-2⟩ ⟨0,-5⟩ 3))))
private theorem c_9 : checkTwoVarTree true (-180224) (892928) (16384) (8192) (-622592) (688128) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨1,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨34,-2⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,-2⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-180224) (909312) (16384) (8192) (-622592) (688128) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-180224) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,66⟩ ⟨4,-9⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨1,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨156,14⟩ ⟨3,-7⟩ 3))) (.leaf ⟨0,0⟩ ⟨176,76⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨188,-12⟩ ⟨1,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨67,0⟩ ⟨0,-4⟩ 5))))
private theorem c_12 : checkTwoVarTree true (-147456) (892928) (16384) (8192) (-622592) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨37,5⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨77,0⟩ ⟨0,-3⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,16⟩ ⟨2,-5⟩ 4))) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 5)))
private theorem c_13 : checkTwoVarTree true (-147456) (909312) (16384) (8192) (-622592) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-147456) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-163840) (901120) (32768) (16384) (-622592) (688128) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .splitX2 t_7 t_16
private theorem c_17 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-622592) (688128) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := .splitY2 t_0 t_17
private theorem c_18 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-622592) (688128) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_0 c_17
private def t_19 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨-3,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 6)))))
private theorem c_19 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-557056) (688128) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-2⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨0,2⟩ ⟨212,-16⟩ ⟨2,-1⟩ 7))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,-1⟩ 5))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-28⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨1,-8⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨120,-8⟩ ⟨1,-7⟩ 3)) .skip))))) .skip)))
private theorem c_21 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨204,-44⟩ ⟨0,0⟩ ⟨-9,-2⟩ 3)) .skip) .skip)
private theorem c_22 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-557056) (753664) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨6,-5⟩ 5)) (.leaf ⟨0,0⟩ ⟨150,6⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨3,-3⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_23 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.leafQ3 5)) .skip) .skip))
private theorem c_24 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-557056) (770048) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-557056) (753664) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨0,2⟩ ⟨204,-24⟩ ⟨4,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 6)))
private theorem c_26 : checkTwoVarTree true (-245760) (901120) (16384) (16384) (-557056) (753664) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨208,0⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨6,-5⟩ 8)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3))))
private theorem c_27 : checkTwoVarTree true (-212992) (901120) (16384) (16384) (-557056) (753664) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-229376) (901120) (32768) (16384) (-557056) (753664) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨214,-36⟩ ⟨4,-7⟩ 4)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 6)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨148,8⟩ ⟨1,-1⟩ 3)))))) .skip)
private theorem c_30 : checkTwoVarTree true (-163840) (868352) (32768) (16384) (-557056) (753664) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-60⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-20⟩ ⟨3,-7⟩ 5)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨212,-44⟩ ⟨2,-3⟩ 3) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 5)))))
private theorem c_31 : checkTwoVarTree true (-180224) (892928) (16384) (8192) (-557056) (753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨148,2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-56⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 6)))
private theorem c_32 : checkTwoVarTree true (-180224) (909312) (16384) (8192) (-557056) (753664) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-180224) (901120) (16384) (16384) (-557056) (753664) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨200,16⟩ ⟨3,-7⟩ 3))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 7)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))))
private theorem c_34 : checkTwoVarTree true (-147456) (901120) (16384) (16384) (-557056) (753664) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-163840) (901120) (32768) (16384) (-557056) (753664) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-557056) (753664) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitY2 t_22 t_37
private theorem c_38 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_22 c_37
private def t_39 : TwoVarTree := .splitX3 t_21 t_38
private theorem c_39 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_21 c_38
private def t_40 : TwoVarTree := .splitY3 t_20 t_39
private theorem c_40 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_20 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-622592) (688128) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_42 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-622592) (671744) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨198,46⟩ ⟨3,-11⟩ 3) (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨-1,-6⟩ 3)) (.leaf ⟨0,4⟩ ⟨200,76⟩ ⟨3,-8⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,4⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨58,2⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨156,70⟩ ⟨1,-5⟩ 3)))
private theorem c_43 : checkTwoVarTree true (-114688) (901120) (16384) (16384) (-622592) (671744) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨118,-8⟩ ⟨-1,-5⟩ 4) (.splitY2 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨108,0⟩ ⟨1,-5⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨3,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨164,76⟩ ⟨2,-7⟩ 3)))
private theorem c_44 : checkTwoVarTree true (-81920) (901120) (16384) (16384) (-622592) (671744) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-622592) (671744) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-622592) (671744) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨15,0⟩ ⟨0,-1⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨110,-12⟩ ⟨-1,-8⟩ 4))) (.leaf ⟨0,2⟩ ⟨218,76⟩ ⟨4,-13⟩ 6)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-7⟩ 5)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-16⟩ ⟨-1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨40,-6⟩ ⟨0,-3⟩ 5))))))
private theorem c_47 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-622592) (704512) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨134,0⟩ ⟨1,-6⟩ 7)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨204,52⟩ ⟨5,-10⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨160,24⟩ ⟨1,-7⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,50⟩ ⟨4,-9⟩ 2) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨2,-7⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨164,36⟩ ⟨3,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨160,32⟩ ⟨3,-9⟩ 2)))))))
private theorem c_49 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-622592) (688128) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_41 t_50
private theorem c_51 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-622592) (688128) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_41 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-557056) (688128) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_53 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_54 : checkTwoVarTree true (-114688) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,1⟩ ⟨68,4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨70,-5⟩ ⟨0,0⟩ 6))))
private theorem c_55 : checkTwoVarTree true (-81920) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨-7,-13⟩ ⟨0,0⟩ 3))))
private theorem c_58 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-13⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨176,84⟩ ⟨2,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-8⟩ ⟨-1,-8⟩ 7)) (.leaf ⟨128,0⟩ ⟨-7,-13⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,80⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-13⟩ 3))))
private theorem c_59 : checkTwoVarTree true (-49152) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨64,0⟩ ⟨-3,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨-2,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨82,-8⟩ ⟨-1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-3⟩ 3))))
private theorem c_60 : checkTwoVarTree true (-16384) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-32768) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitX2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-557056) (688128) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitY2 t_52 t_63
private theorem c_64 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-557056) (688128) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_52 c_63
private def t_65 : TwoVarTree := .splitX3 t_51 t_64
private theorem c_65 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_51 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-557056) (753664) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,-1⟩ 5) .skip)))) .skip))
private theorem c_68 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨0,2⟩ ⟨140,-8⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨200,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_69 : checkTwoVarTree true (-114688) (901120) (16384) (16384) (-557056) (737280) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨170,4⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨68,-2⟩ ⟨0,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨-3,-8⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨-1,-10⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,-1⟩ 4)))
private theorem c_70 : checkTwoVarTree true (-81920) (901120) (16384) (16384) (-557056) (737280) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-557056) (737280) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨200,-20⟩ ⟨1,-5⟩ 6))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨30,-2⟩ ⟨0,-1⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨218,-48⟩ ⟨1,-14⟩ 4)))))))
private theorem c_73 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨-1,-6⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 3)))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨174,72⟩ ⟨3,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨78,12⟩ ⟨0,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨74,8⟩ ⟨0,-4⟩ 5))) (.leaf ⟨0,8⟩ ⟨176,48⟩ ⟨4,-5⟩ 6)))
private theorem c_76 : checkTwoVarTree true (-49152) (901120) (16384) (16384) (-557056) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨45,10⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨114,16⟩ ⟨-1,-7⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨-1,-7⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨-2,-7⟩ 4)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨-1,-6⟩ 4)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨68,18⟩ ⟨1,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨80,8⟩ ⟨-1,-4⟩ 5)))
private theorem c_77 : checkTwoVarTree true (-16384) (901120) (16384) (16384) (-557056) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-32768) (901120) (32768) (16384) (-557056) (737280) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨0,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨55,6⟩ ⟨0,-4⟩ 5)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-8⟩ 3)) .skip)))))
private theorem c_80 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_74 t_81
private theorem c_82 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-557056) (753664) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .splitY2 t_67 t_82
private theorem c_83 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_67 c_82
private def t_84 : TwoVarTree := .splitX3 t_66 t_83
private theorem c_84 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_66 c_83
private def t_85 : TwoVarTree := .splitY3 t_65 t_84
private theorem c_85 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_65 c_84
private def t_86 : TwoVarTree := .splitX2 t_40 t_85
private theorem c_86 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-589824) (720896) (65536) (65536) t_86 = true := combine_splitX2 (by decide) c_40 c_85

def s3_tree_95 : TwoVarTree := t_86
theorem s3_cert_95 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-589824) (720896) (65536) (65536) s3_tree_95 = true := c_86

end DualSmale
