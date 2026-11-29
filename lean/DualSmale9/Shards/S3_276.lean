import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨37,-4⟩ ⟨0,-2⟩ 5)) (.splitY2 .skip (.splitY3 (.leaf ⟨-2,6⟩ ⟨204,66⟩ ⟨1,-8⟩ 2) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨57,6⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,2⟩ ⟨126,12⟩ ⟨-1,-8⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨114,14⟩ ⟨-1,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨22,1⟩ ⟨0,-1⟩ 3))))))) .skip)
private theorem c_1 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨110,16⟩ ⟨-2,-7⟩ 6) (.leaf ⟨0,1⟩ ⟨72,21⟩ ⟨0,-4⟩ 2)) (.leaf ⟨0,1⟩ ⟨23,1⟩ ⟨0,-1⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨84,0⟩ ⟨-1,-5⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨162,14⟩ ⟨-1,-10⟩ 2) (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨-3,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨100,8⟩ ⟨-1,-5⟩ 7)))))) .skip)
private theorem c_2 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-491520) (819200) (32768) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-491520) (819200) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-425984) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨64,0⟩ ⟨0,0⟩ 6))))))
private theorem c_6 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-425984) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,16⟩ ⟨178,12⟩ ⟨8,-13⟩ 4) .skip))) (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (16384) (892928) (16384) (8192) (-425984) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (16384) (909312) (16384) (8192) (-425984) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (16384) (901120) (16384) (16384) (-425984) (802816) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 3) .skip) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (49152) (892928) (16384) (8192) (-425984) (802816) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,2⟩ ⟨29,-2⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-10⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,6⟩ ⟨89,-16⟩ ⟨0,0⟩ 5)))
private theorem c_11 : checkTwoVarTree true (49152) (909312) (16384) (8192) (-425984) (802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (49152) (901120) (16384) (16384) (-425984) (802816) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-425984) (802816) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_6 t_13
private theorem c_14 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-425984) (802816) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨0,4⟩ ⟨73,-12⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨29,-2⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨0,4⟩ ⟨71,-9⟩ ⟨0,0⟩ 3) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,12⟩ ⟨164,-4⟩ ⟨2,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,12⟩ ⟨176,-12⟩ ⟨1,-3⟩ 4)))))))
private theorem c_15 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-425984) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,12⟩ ⟨146,0⟩ ⟨-1,-7⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))))) (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨182,18⟩ ⟨-2,-11⟩ 4))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-3,-11⟩ 3) .skip) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,12⟩ ⟨146,-2⟩ ⟨-1,-7⟩ 4)))))
private theorem c_17 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-425984) (802816) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,8⟩ ⟨148,0⟩ ⟨-2,-7⟩ 7) (.leaf ⟨0,4⟩ ⟨70,4⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,8⟩ ⟨184,-8⟩ ⟨-3,-9⟩ 8)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (81920) (892928) (16384) (8192) (-425984) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨0,10⟩ ⟨208,-4⟩ ⟨-1,-6⟩ 5) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_19 : checkTwoVarTree true (81920) (909312) (16384) (8192) (-425984) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-425984) (802816) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,21⟩ ⟨184,-4⟩ ⟨5,-12⟩ 4) (.leaf ⟨0,6⟩ ⟨74,1⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,7⟩ ⟨70,2⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨0,13⟩ ⟨196,-16⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,6⟩ ⟨79,-8⟩ ⟨0,0⟩ 3)))
private theorem c_21 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-425984) (802816) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-425984) (802816) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-425984) (802816) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨188,0⟩ ⟨-3,-10⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,16⟩ ⟨-1,-6⟩ 4))))))
private theorem c_24 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-442368) (835584) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨114,8⟩ ⟨3,-8⟩ 5))) (.splitX2 (.leaf ⟨0,3⟩ ⟨34,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_25 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-409600) (835584) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-425984) (835584) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-425984) (819200) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := .splitY2 t_5 t_28
private theorem c_29 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-425984) (819200) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_5 c_28
private def t_30 : TwoVarTree := .splitX3 t_4 t_29
private theorem c_30 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_4 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-458752) (884736) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-458752) (851968) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-491520) (819200) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨130,52⟩ ⟨3,-8⟩ 4) (.leaf ⟨0,8⟩ ⟨172,4⟩ ⟨3,-10⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨144,-4⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,13⟩ ⟨184,0⟩ ⟨5,-9⟩ 3)))))
private theorem c_34 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-507904) (802816) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨96,16⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,11⟩ ⟨132,0⟩ ⟨1,-5⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨-1,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨142,-16⟩ ⟨-2,-5⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨-1,5⟩ ⟨176,16⟩ ⟨1,-9⟩ 3) (.leaf ⟨-1,11⟩ ⟨140,8⟩ ⟨3,-7⟩ 3)) (.leaf ⟨0,2⟩ ⟨116,-4⟩ ⟨0,-5⟩ 4))))
private theorem c_35 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-475136) (802816) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-491520) (802816) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-491520) (835584) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,9⟩ ⟨202,16⟩ ⟨3,-10⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨116,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨-1,9⟩ ⟨170,32⟩ ⟨4,-7⟩ 3)))))
private theorem c_39 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-491520) (802816) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,11⟩ ⟨148,-16⟩ ⟨2,-6⟩ 4)) (.splitX2 (.leaf ⟨-1,7⟩ ⟨180,32⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,4⟩ ⟨80,4⟩ ⟨1,-3⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨208,24⟩ ⟨4,-9⟩ 2) (.leaf ⟨0,8⟩ ⟨186,0⟩ ⟨3,-8⟩ 2)) (.leaf ⟨0,1⟩ ⟨128,-16⟩ ⟨-1,-3⟩ 3)))
private theorem c_40 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-491520) (802816) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨218,18⟩ ⟨3,-9⟩ 2) (.leaf ⟨1,6⟩ ⟨218,-14⟩ ⟨2,-9⟩ 2)) (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨1,-6⟩ 4)) (.splitX3 (.leaf ⟨0,4⟩ ⟨122,-14⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨-1,-3⟩ 4)))
private theorem c_41 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-491520) (802816) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-491520) (802816) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-491520) (802816) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,7⟩ ⟨126,4⟩ ⟨3,-7⟩ 3)) (.leaf ⟨0,4⟩ ⟨90,5⟩ ⟨2,-5⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨154,16⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,2⟩ ⟨176,0⟩ ⟨1,-7⟩ 2))))))
private theorem c_44 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-491520) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_38 t_45
private theorem c_46 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-491520) (819200) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitY2 t_33 t_46
private theorem c_47 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-491520) (819200) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_33 c_46
private def t_48 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,14⟩ ⟨154,0⟩ ⟨1,-8⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨-5,22⟩ ⟨158,16⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,3⟩ ⟨66,-2⟩ ⟨0,-3⟩ 3)))))) .skip))
private theorem c_48 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-425984) (819200) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨70,-2⟩ ⟨-1,-3⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,41⟩ ⟨184,0⟩ ⟨0,0⟩ 6) .skip)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,13⟩ ⟨148,14⟩ ⟨3,-10⟩ 3)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨126,-2⟩ ⟨-2,-5⟩ 3))) (.splitX2 (.leaf ⟨-1,11⟩ ⟨114,16⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-425984) (802816) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,16⟩ ⟨176,-16⟩ ⟨-1,-9⟩ 3)) (.splitY2 (.leaf ⟨0,16⟩ ⟨168,-16⟩ ⟨-1,-8⟩ 3) (.leaf ⟨0,4⟩ ⟨156,-8⟩ ⟨-2,-9⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨2,13⟩ ⟨174,-16⟩ ⟨1,-11⟩ 5) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨-1,-7⟩ 4)) (.splitX2 (.leaf ⟨1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,23⟩ ⟨126,0⟩ ⟨0,0⟩ 3))))
private theorem c_50 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-425984) (802816) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-425984) (802816) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-425984) (835584) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-425984) (819200) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-4⟩ ⟨-2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨-2,-5⟩ 4)) (.leaf ⟨-1,12⟩ ⟨138,2⟩ ⟨2,-8⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨106,-2⟩ ⟨-2,-7⟩ 6)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨-2,-7⟩ 4)))))
private theorem c_54 : checkTwoVarTree true (147456) (892928) (16384) (8192) (-425984) (819200) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨-1,12⟩ ⟨112,-2⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,18⟩ ⟨-1,-6⟩ 4)) (.leaf ⟨0,11⟩ ⟨152,0⟩ ⟨2,-7⟩ 8)) (.splitX2 (.leaf ⟨-1,12⟩ ⟨130,0⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨130,8⟩ ⟨-2,-7⟩ 3))))
private theorem c_55 : checkTwoVarTree true (147456) (909312) (16384) (8192) (-425984) (819200) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨154,40⟩ ⟨0,-7⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,11⟩ ⟨116,-16⟩ ⟨1,-8⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨-1,-10⟩ 5) (.leaf ⟨1,12⟩ ⟨164,-16⟩ ⟨1,-8⟩ 2)))))
private theorem c_57 : checkTwoVarTree true (180224) (892928) (16384) (8192) (-425984) (819200) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨0,6⟩ ⟨57,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,12⟩ ⟨164,-16⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨60,8⟩ ⟨0,-3⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-3,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨144,50⟩ ⟨1,-8⟩ 2))))
private theorem c_58 : checkTwoVarTree true (180224) (909312) (16384) (8192) (-425984) (819200) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-425984) (819200) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY2 t_53 t_60
private theorem c_61 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_53 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,9⟩ ⟨120,8⟩ ⟨2,-7⟩ 4)) (.splitX2 (.leaf ⟨-1,40⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,12⟩ ⟨148,-16⟩ ⟨-1,-4⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨172,-16⟩ ⟨-2,-7⟩ 4) (.leaf ⟨0,7⟩ ⟨118,16⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,2⟩ ⟨11,-1⟩ ⟨0,0⟩ 5)))
private theorem c_62 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-425984) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨144,8⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,4⟩ ⟨212,-14⟩ ⟨0,-9⟩ 3)) (.splitX2 (.leaf ⟨0,9⟩ ⟨110,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨74,-10⟩ ⟨-1,-2⟩ 4))) (.splitX3 (.leaf ⟨0,8⟩ ⟨168,-8⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨30,4⟩ ⟨0,-1⟩ 4)))
private theorem c_63 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-425984) (802816) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-425984) (802816) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨156,0⟩ ⟨-2,-9⟩ 3)) (.splitY2 .skip (.leaf ⟨0,7⟩ ⟨120,16⟩ ⟨1,-5⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,8⟩ ⟨182,8⟩ ⟨1,-9⟩ 4) (.leaf ⟨0,8⟩ ⟨188,0⟩ ⟨1,-9⟩ 3)))))
private theorem c_65 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-425984) (835584) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-425984) (819200) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨130,-4⟩ ⟨-1,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨80,-14⟩ ⟨-1,-2⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨156,0⟩ ⟨-1,-8⟩ 3)) (.leaf ⟨0,4⟩ ⟨70,0⟩ ⟨1,-4⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨110,12⟩ ⟨-1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨106,10⟩ ⟨-1,-4⟩ 4))))
private theorem c_67 : checkTwoVarTree true (212992) (892928) (16384) (8192) (-425984) (819200) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨192,2⟩ ⟨-1,-6⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨122,-4⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨88,-16⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-5⟩ 3)))
private theorem c_68 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-425984) (819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨30,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,16⟩ ⟨0,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨80,0⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨176,8⟩ ⟨1,-8⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨70,-4⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨134,16⟩ ⟨0,-5⟩ 3))))
private theorem c_70 : checkTwoVarTree true (245760) (892928) (16384) (8192) (-425984) (819200) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨44,4⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,12⟩ ⟨148,-32⟩ ⟨1,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨128,32⟩ ⟨1,-5⟩ 3)))
private theorem c_71 : checkTwoVarTree true (245760) (909312) (16384) (8192) (-425984) (819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-425984) (819200) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitX2 t_61 t_74
private theorem c_75 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-425984) (819200) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_61 c_74
private def t_76 : TwoVarTree := .splitY2 t_48 t_75
private theorem c_76 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-425984) (819200) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_48 c_75
private def t_77 : TwoVarTree := .splitX3 t_47 t_76
private theorem c_77 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_47 c_76
private def t_78 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨166,-12⟩ ⟨1,-8⟩ 4))))))) .skip) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨160,8⟩ ⟨1,-8⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨102,12⟩ ⟨-1,-5⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,2⟩ ⟨-1,-5⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨146,6⟩ ⟨1,-8⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨134,-16⟩ ⟨-2,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨160,-16⟩ ⟨-2,-5⟩ 3)))))) .skip))))
private theorem c_78 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-458752) (884736) (65536) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-458752) (851968) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX2 t_32 t_79
private theorem c_80 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-458752) (851968) (65536) (65536) t_80 = true := combine_splitX2 (by decide) c_32 c_79

def s3_tree_276 : TwoVarTree := t_80
theorem s3_cert_276 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-458752) (851968) (65536) (65536) s3_tree_276 = true := c_80

end DualSmale
