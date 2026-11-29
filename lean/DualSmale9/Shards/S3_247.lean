import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-622592) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨194,90⟩ ⟨7,-9⟩ 2) (.leaf ⟨1,1⟩ ⟨130,30⟩ ⟨3,-5⟩ 2))) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨216,70⟩ ⟨5,-8⟩ 5)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨170,32⟩ ⟨2,-7⟩ 4) (.leaf ⟨1,3⟩ ⟨218,-10⟩ ⟨1,-9⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨212,60⟩ ⟨4,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨92,16⟩ ⟨1,-3⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-622592) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨176,36⟩ ⟨3,-9⟩ 2) (.leaf ⟨3,8⟩ ⟨144,-8⟩ ⟨3,-6⟩ 8))) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨214,62⟩ ⟨5,-11⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-622592) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-32⟩ ⟨0,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨188,-32⟩ ⟨1,-7⟩ 5)) .skip) (.splitX2 (.leaf ⟨0,5⟩ ⟨170,50⟩ ⟨5,-6⟩ 3) (.leaf ⟨1,4⟩ ⟨218,10⟩ ⟨3,-8⟩ 3))) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨190,-28⟩ ⟨1,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-2⟩ ⟨1,-4⟩ 3)) .skip) (.leaf ⟨1,1⟩ ⟨216,84⟩ ⟨4,-5⟩ 4))))
private theorem c_4 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-638976) (671744) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,5⟩ ⟨186,38⟩ ⟨3,-6⟩ 5) (.leaf ⟨0,1⟩ ⟨184,0⟩ ⟨1,-6⟩ 6)) (.splitY2 (.leaf ⟨128,0⟩ ⟨-8,-27⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨184,-8⟩ ⟨0,-3⟩ 4))))
private theorem c_5 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-606208) (671744) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-622592) (671744) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,9⟩ ⟨218,26⟩ ⟨5,-9⟩ 4)) .skip)) (.splitX2 (.leaf ⟨1,1⟩ ⟨214,32⟩ ⟨3,-9⟩ 3) (.leaf ⟨5,10⟩ ⟨136,-32⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨126,0⟩ ⟨1,-4⟩ 4) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨144,56⟩ ⟨3,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨186,-24⟩ ⟨0,-5⟩ 3))))))
private theorem c_7 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-622592) (704512) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-622592) (688128) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-622592) (688128) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-557056) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨56,0⟩ ⟨-3,-7⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨-3,-7⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 2))))
private theorem c_12 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,40⟩ ⟨2,-11⟩ 3) (.leaf ⟨1,1⟩ ⟨204,20⟩ ⟨1,-11⟩ 2)) (.leaf ⟨0,0⟩ ⟨144,56⟩ ⟨1,-7⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨102,16⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,-7⟩ 3))))
private theorem c_13 : checkTwoVarTree true (16384) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨134,40⟩ ⟨3,-7⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨4,-12⟩ 2) (.leaf ⟨0,1⟩ ⟨148,40⟩ ⟨2,-7⟩ 3))) (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨-1,-4⟩ 5)))
private theorem c_14 : checkTwoVarTree true (49152) (892928) (16384) (8192) (-557056) (688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨188,-16⟩ ⟨-1,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨118,0⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨98,18⟩ ⟨1,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨192,16⟩ ⟨0,-7⟩ 3)))
private theorem c_15 : checkTwoVarTree true (49152) (909312) (16384) (8192) (-557056) (688128) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (49152) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1) (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-12⟩ 5) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,13⟩ ⟨208,4⟩ ⟨3,-8⟩ 8) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_19 : checkTwoVarTree true (81920) (868352) (16384) (16384) (-557056) (688128) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-4,-15⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-4,-15⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-8,-27⟩ ⟨0,0⟩ 8) (.leaf ⟨1,1⟩ ⟨154,52⟩ ⟨3,-6⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 1))))
private theorem c_20 : checkTwoVarTree true (114688) (868352) (16384) (16384) (-557056) (688128) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,5⟩ ⟨212,48⟩ ⟨3,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨150,0⟩ ⟨-1,-4⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨192,16⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨120,32⟩ ⟨1,-4⟩ 3))))
private theorem c_22 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨124,0⟩ ⟨0,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,9⟩ ⟨144,-4⟩ ⟨1,-4⟩ 5) (.splitY2 (.leaf ⟨1,17⟩ ⟨212,0⟩ ⟨4,-8⟩ 6) (.leaf ⟨1,1⟩ ⟨156,32⟩ ⟨2,-5⟩ 2))) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨0,-4⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨0,-4⟩ 5)))
private theorem c_23 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitX2 t_18 t_25
private theorem c_26 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-557056) (688128) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitY2 t_11 t_26
private theorem c_27 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-557056) (688128) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_11 c_26
private def t_28 : TwoVarTree := .splitX3 t_10 t_27
private theorem c_28 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_10 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-557056) (753664) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨184,42⟩ ⟨3,-12⟩ 3) (.leaf ⟨1,3⟩ ⟨98,-4⟩ ⟨1,-6⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,32⟩ ⟨3,-8⟩ 2)) (.leaf ⟨4,11⟩ ⟨218,-20⟩ ⟨5,-17⟩ 3)))))
private theorem c_31 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-573440) (737280) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-540672) (737280) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨100,36⟩ ⟨2,-7⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨132,20⟩ ⟨1,-7⟩ 3) .skip) (.leaf ⟨0,4⟩ ⟨120,16⟩ ⟨1,-7⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨-2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨126,48⟩ ⟨1,-7⟩ 3)))
private theorem c_33 : checkTwoVarTree true (16384) (901120) (16384) (16384) (-540672) (737280) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨3,11⟩ ⟨136,0⟩ ⟨2,-5⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨98,-4⟩ ⟨-1,-4⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-4⟩ 6))) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨-1,-5⟩ 5))
private theorem c_34 : checkTwoVarTree true (49152) (901120) (16384) (16384) (-540672) (737280) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-540672) (737280) (16384) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-540672) (737280) (16384) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-8⟩ 5)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-24⟩ ⟨-1,-5⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨214,-10⟩ ⟨4,-16⟩ 6)))))))
private theorem c_38 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨182,40⟩ ⟨4,-9⟩ 3) (.leaf ⟨0,5⟩ ⟨186,22⟩ ⟨3,-9⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨190,84⟩ ⟨5,-9⟩ 5) (.leaf ⟨0,1⟩ ⟨178,74⟩ ⟨4,-7⟩ 4)))))
private theorem c_40 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-573440) (737280) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,26⟩ ⟨218,-26⟩ ⟨6,-14⟩ 5) .skip)) (.leaf ⟨-1,15⟩ ⟨210,44⟩ ⟨7,-12⟩ 5)))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨158,48⟩ ⟨2,-9⟩ 4) (.leaf ⟨0,1⟩ ⟨170,26⟩ ⟨1,-9⟩ 7)) (.leaf ⟨0,4⟩ ⟨112,12⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨138,70⟩ ⟨3,-6⟩ 6) (.leaf ⟨0,1⟩ ⟨114,0⟩ ⟨0,-4⟩ 3))))
private theorem c_41 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-540672) (737280) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨78,16⟩ ⟨1,-5⟩ 3)) (.leaf ⟨3,6⟩ ⟨156,-34⟩ ⟨-1,-5⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,13⟩ ⟨218,4⟩ ⟨6,-16⟩ 5) (.leaf ⟨0,1⟩ ⟨208,90⟩ ⟨5,-11⟩ 7))))))
private theorem c_43 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-557056) (753664) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY2 t_30 t_45
private theorem c_46 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_30 c_45
private def t_47 : TwoVarTree := .splitX3 t_29 t_46
private theorem c_47 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_29 c_46
private def t_48 : TwoVarTree := .splitY3 t_28 t_47
private theorem c_48 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_28 c_47
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4))))) .skip))
private theorem c_49 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-622592) (688128) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨13,36⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip)))) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,15⟩ ⟨218,4⟩ ⟨5,-7⟩ 4) .skip) (.leaf ⟨3,7⟩ ⟨218,-58⟩ ⟨0,-6⟩ 3)) (.leaf ⟨5,10⟩ ⟨148,-48⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,11⟩ ⟨218,28⟩ ⟨5,-6⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨154,56⟩ ⟨3,-3⟩ 2) (.leaf ⟨1,15⟩ ⟨198,-16⟩ ⟨3,-4⟩ 5)) (.leaf ⟨0,1⟩ ⟨154,64⟩ ⟨2,-3⟩ 6))))
private theorem c_50 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-638976) (671744) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨-3,-14⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-8,-51⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨-4,-25⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,13⟩ ⟨218,-26⟩ ⟨3,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨200,-32⟩ ⟨1,-4⟩ 5)))
private theorem c_51 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-606208) (671744) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-622592) (671744) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨2,5⟩ ⟨208,-56⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,7⟩ ⟨218,38⟩ ⟨5,-6⟩ 2))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨-1,7⟩ ⟨218,32⟩ ⟨4,-5⟩ 5)) .skip)))
private theorem c_53 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-638976) (704512) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨218,-18⟩ ⟨3,-6⟩ 3)))) .skip)) (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨208,30⟩ ⟨5,-7⟩ 5)) (.leaf ⟨5,16⟩ ⟨154,-26⟩ ⟨4,-9⟩ 3)) (.leaf ⟨-3,13⟩ ⟨202,60⟩ ⟨7,-7⟩ 5)) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨154,22⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,7⟩ ⟨110,8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨3,13⟩ ⟨216,-30⟩ ⟨3,-6⟩ 2)) (.leaf ⟨0,3⟩ ⟨218,2⟩ ⟨2,-5⟩ 5))))
private theorem c_54 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-606208) (704512) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-622592) (704512) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-6,-51⟩ ⟨0,0⟩ 2) (.leaf ⟨2,11⟩ ⟨202,-24⟩ ⟨1,-4⟩ 2)) (.leaf ⟨128,0⟩ ⟨-8,-85⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,13⟩ ⟨188,0⟩ ⟨2,-3⟩ 2) .skip) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-8,-81⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨154,-6⟩ ⟨1,-3⟩ 4))) (.leaf ⟨2,6⟩ ⟨212,-38⟩ ⟨1,-4⟩ 3)))
private theorem c_57 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-622592) (671744) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2) .skip))) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,32⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,6⟩ ⟨210,-42⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨1,4⟩ ⟨218,-12⟩ ⟨0,-4⟩ 2)))
private theorem c_58 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-622592) (671744) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-622592) (671744) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,6⟩ ⟨218,-24⟩ ⟨1,-6⟩ 3)) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨0,14⟩ ⟨154,-2⟩ ⟨3,-4⟩ 3))))
private theorem c_60 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-622592) (704512) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-622592) (688128) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨138,18⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,9⟩ ⟨188,0⟩ ⟨2,-3⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨-2,21⟩ ⟨202,44⟩ ⟨8,-8⟩ 3) .skip) (.leaf ⟨2,6⟩ ⟨218,-40⟩ ⟨1,-6⟩ 3))) (.splitY3 (.leaf ⟨1,6⟩ ⟨218,38⟩ ⟨3,-4⟩ 3) (.splitX3 (.leaf ⟨2,3⟩ ⟨218,-24⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,6⟩ ⟨218,14⟩ ⟨3,-5⟩ 2))))
private theorem c_62 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,-24⟩ ⟨0,-4⟩ 3) (.leaf ⟨2,4⟩ ⟨212,-48⟩ ⟨1,-3⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨186,-16⟩ ⟨1,-3⟩ 3)) (.splitY3 (.leaf ⟨0,4⟩ ⟨214,20⟩ ⟨2,-3⟩ 2) .skip)) (.leaf ⟨2,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,3⟩ ⟨152,-14⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨2,2⟩ ⟨212,-30⟩ ⟨0,-3⟩ 4) (.leaf ⟨3,13⟩ ⟨218,-34⟩ ⟨3,-5⟩ 2))))
private theorem c_63 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-622592) (688128) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-622592) (688128) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitX2 t_56 t_65
private theorem c_66 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-622592) (688128) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_56 c_65
private def t_67 : TwoVarTree := .splitY2 t_49 t_66
private theorem c_67 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-622592) (688128) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_49 c_66
private def t_68 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨22,0⟩ ⟨-1,-36⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨48,0⟩ ⟨-3,-98⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨80,0⟩ ⟨-5,-178⟩ ⟨0,0⟩ 3)))))))
private theorem c_68 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-557056) (688128) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-15⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-15⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,17⟩ ⟨214,10⟩ ⟨5,-9⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨3,13⟩ ⟨218,-20⟩ ⟨3,-8⟩ 2) (.leaf ⟨3,21⟩ ⟨218,-14⟩ ⟨5,-9⟩ 3)))) (.leaf ⟨1,2⟩ ⟨164,16⟩ ⟨1,-5⟩ 3))))
private theorem c_69 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-557056) (688128) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-8,-55⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨-4,-25⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-7,-50⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-8,-53⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,4⟩ ⟨176,0⟩ ⟨1,-4⟩ 4) (.splitX3 (.leaf ⟨3,11⟩ ⟨142,-32⟩ ⟨1,-4⟩ 5) (.leaf ⟨1,4⟩ ⟨184,-4⟩ ⟨1,-5⟩ 3))))
private theorem c_70 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-557056) (688128) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨142,-32⟩ ⟨-1,-2⟩ 4) (.splitX3 (.leaf ⟨1,9⟩ ⟨218,2⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,1⟩ ⟨154,-32⟩ ⟨-1,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-60⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,8⟩ ⟨180,-16⟩ ⟨1,-5⟩ 4)))
private theorem c_72 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨154,-8⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨142,-16⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,3⟩ ⟨16,0⟩ ⟨0,0⟩ 5))
private theorem c_73 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-557056) (688128) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨-2,69⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_76 : checkTwoVarTree true (212992) (860160) (16384) (8192) (-557056) (671744) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨2,9⟩ ⟨218,-52⟩ ⟨0,-7⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨-1,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨-1,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-10,-89⟩ ⟨0,0⟩ 3) (.leaf ⟨0,33⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_77 : checkTwoVarTree true (212992) (860160) (16384) (8192) (-557056) (704512) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (212992) (860160) (16384) (8192) (-557056) (688128) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨1,4⟩ ⟨170,4⟩ ⟨1,-3⟩ 3) (.splitX3 (.leaf ⟨0,9⟩ ⟨214,20⟩ ⟨3,-5⟩ 3) (.leaf ⟨1,4⟩ ⟨184,-44⟩ ⟨0,-4⟩ 2)))
private theorem c_79 : checkTwoVarTree true (212992) (876544) (16384) (8192) (-557056) (688128) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-557056) (688128) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,11⟩ ⟨184,-20⟩ ⟨1,-3⟩ 4) (.splitX3 (.leaf ⟨-1,24⟩ ⟨154,6⟩ ⟨4,-5⟩ 3) (.leaf ⟨2,12⟩ ⟨200,-32⟩ ⟨1,-4⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨3,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_81 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-557056) (688128) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,7⟩ ⟨126,14⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-1,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨82,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨82,-16⟩ ⟨0,-1⟩ 4)))
private theorem c_83 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-557056) (688128) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_75 t_84
private theorem c_85 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-557056) (688128) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_75 c_84
private def t_86 : TwoVarTree := .splitY2 t_68 t_85
private theorem c_86 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-557056) (688128) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_68 c_85
private def t_87 : TwoVarTree := .splitX3 t_67 t_86
private theorem c_87 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_67 c_86
private def t_88 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,32⟩ ⟨3,-6⟩ 3)) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨0,7⟩ ⟨156,-2⟩ ⟨1,-3⟩ 5)) .skip)))) .skip) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨218,-68⟩ ⟨0,-5⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,-44⟩ ⟨1,-6⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨130,-26⟩ ⟨1,-3⟩ 3)))) (.splitY2 (.splitX2 (.leaf ⟨-1,25⟩ ⟨218,26⟩ ⟨9,-10⟩ 3) (.splitY3 (.leaf ⟨2,6⟩ ⟨208,-38⟩ ⟨-1,-3⟩ 3) .skip)) (.leaf ⟨-1,4⟩ ⟨218,74⟩ ⟨2,-5⟩ 3))))) .skip)))
private theorem c_88 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 2) .skip))))))) .skip))
private theorem c_89 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-557056) (753664) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,42⟩ ⟨3,-10⟩ 2)) (.leaf ⟨1,5⟩ ⟨42,-4⟩ ⟨1,-2⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,26⟩ ⟨200,8⟩ ⟨7,-10⟩ 2) (.leaf ⟨1,3⟩ ⟨140,0⟩ ⟨1,-5⟩ 2)) (.leaf ⟨4,27⟩ ⟨218,-16⟩ ⟨6,-11⟩ 3)))))
private theorem c_90 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,40⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,11⟩ ⟨218,16⟩ ⟨5,-10⟩ 4)) (.leaf ⟨1,13⟩ ⟨218,-10⟩ ⟨3,-10⟩ 4)) (.splitX3 (.leaf ⟨1,2⟩ ⟨212,-50⟩ ⟨-1,-7⟩ 5) (.leaf ⟨0,4⟩ ⟨88,0⟩ ⟨1,-3⟩ 3)))
private theorem c_91 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-557056) (737280) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨148,10⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,7⟩ ⟨218,-26⟩ ⟨2,-9⟩ 3)) (.leaf ⟨1,7⟩ ⟨154,-20⟩ ⟨1,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨2,-7⟩ 2) (.leaf ⟨-1,8⟩ ⟨206,4⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨0,-3⟩ 3)))
private theorem c_92 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-557056) (737280) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-557056) (737280) (32768) (16384) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨128,10⟩ ⟨3,-6⟩ 2))) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨3,-11⟩ 8)) (.splitY2 (.splitX2 (.leaf ⟨3,17⟩ ⟨212,-12⟩ ⟨6,-12⟩ 5) (.splitY2 .skip (.leaf ⟨-1,15⟩ ⟨218,26⟩ ⟨7,-12⟩ 2))) (.leaf ⟨0,7⟩ ⟨216,-14⟩ ⟨2,-9⟩ 4)))))
private theorem c_95 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨214,-56⟩ ⟨0,-6⟩ 5)) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-2⟩ 3)) .skip)) (.splitY2 .skip (.leaf ⟨4,21⟩ ⟨204,-16⟩ ⟨4,-7⟩ 2))) (.leaf ⟨0,9⟩ ⟨218,14⟩ ⟨3,-7⟩ 4))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨154,-18⟩ ⟨2,-5⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,36⟩ ⟨218,-14⟩ ⟨6,-9⟩ 3) (.leaf ⟨-1,17⟩ ⟨218,-8⟩ ⟨3,-6⟩ 2)) (.leaf ⟨0,7⟩ ⟨216,4⟩ ⟨2,-5⟩ 3))))
private theorem c_97 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨9,28⟩ ⟨218,-38⟩ ⟨7,-14⟩ 3) (.leaf ⟨-2,17⟩ ⟨212,16⟩ ⟨5,-6⟩ 2)) (.leaf ⟨-1,7⟩ ⟨116,16⟩ ⟨1,-2⟩ 3)) (.splitX3 (.leaf ⟨1,7⟩ ⟨218,0⟩ ⟨3,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨62,-8⟩ ⟨0,-1⟩ 2))) (.splitY2 (.splitX3 (.leaf ⟨1,7⟩ ⟨154,-4⟩ ⟨2,-5⟩ 2) (.leaf ⟨1,4⟩ ⟨204,-16⟩ ⟨1,-4⟩ 3)) (.leaf ⟨1,4⟩ ⟨192,-24⟩ ⟨1,-4⟩ 3)))
private theorem c_98 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-557056) (737280) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-557056) (737280) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,14⟩ ⟨218,-4⟩ ⟨6,-9⟩ 3)) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,12⟩ ⟨192,-4⟩ ⟨4,-7⟩ 2))) (.leaf ⟨1,1⟩ ⟨156,-38⟩ ⟨0,-4⟩ 4))))
private theorem c_100 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-573440) (770048) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,19⟩ ⟨218,-22⟩ ⟨4,-8⟩ 4)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨154,26⟩ ⟨3,-6⟩ 3) (.leaf ⟨2,13⟩ ⟨218,4⟩ ⟨5,-8⟩ 3)) (.leaf ⟨2,13⟩ ⟨218,-16⟩ ⟨4,-8⟩ 4)) (.splitY2 (.leaf ⟨1,3⟩ ⟨132,-16⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,3⟩ ⟨150,-20⟩ ⟨1,-4⟩ 3))))
private theorem c_101 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-540672) (770048) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-557056) (770048) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY3 t_99 t_102
private theorem c_103 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_99 c_102
private def t_104 : TwoVarTree := .splitX2 t_96 t_103
private theorem c_104 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-557056) (753664) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_96 c_103
private def t_105 : TwoVarTree := .splitY2 t_89 t_104
private theorem c_105 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_89 c_104
private def t_106 : TwoVarTree := .splitX3 t_88 t_105
private theorem c_106 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_88 c_105
private def t_107 : TwoVarTree := .splitY3 t_87 t_106
private theorem c_107 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_87 c_106
private def t_108 : TwoVarTree := .splitX2 t_48 t_107
private theorem c_108 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-589824) (720896) (65536) (65536) t_108 = true := combine_splitX2 (by decide) c_48 c_107

def s3_tree_247 : TwoVarTree := t_108
theorem s3_cert_247 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-589824) (720896) (65536) (65536) s3_tree_247 = true := c_108

end DualSmale
