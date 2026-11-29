import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_1 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-458752) (688128) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-491520) (753664) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨78,-12⟩ ⟨0,-6⟩ 7)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,8⟩ ⟨188,0⟩ ⟨-2,-9⟩ 7) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,4⟩ ⟨124,8⟩ ⟨-1,-7⟩ 2) .skip)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨102,24⟩ ⟨-1,-7⟩ 5)))))))
private theorem c_3 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨178,14⟩ ⟨-3,-6⟩ 6) (.leaf ⟨64,0⟩ ⟨-3,-7⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-2,-9⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,4⟩ ⟨204,0⟩ ⟨-3,-9⟩ 3) .skip))) (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_4 : checkTwoVarTree true (16384) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨72,8⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,4⟩ ⟨204,-4⟩ ⟨-3,-9⟩ 4)) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_5 : checkTwoVarTree true (16384) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (16384) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,20⟩ ⟨-1,-5⟩ 6) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨100,6⟩ ⟨-1,-6⟩ 4)) (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨100,-2⟩ ⟨2,-6⟩ 3))) (.splitX2 (.leaf ⟨0,4⟩ ⟨128,10⟩ ⟨-1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨-2,-7⟩ 3))))
private theorem c_7 : checkTwoVarTree true (49152) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,48⟩ ⟨0,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,32⟩ ⟨-1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨120,22⟩ ⟨-1,-6⟩ 4)) (.leaf ⟨-2,10⟩ ⟨184,48⟩ ⟨2,-5⟩ 3)))
private theorem c_8 : checkTwoVarTree true (49152) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (49152) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-491520) (753664) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY2 t_3 t_10
private theorem c_11 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-491520) (753664) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-7,-28⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨76,2⟩ ⟨-1,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨-1,-3⟩ 5)))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨-1,-9⟩ 5) (.leaf ⟨1,5⟩ ⟨150,-24⟩ ⟨-2,-9⟩ 3))))))
private theorem c_12 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-2⟩ ⟨-2,-5⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨166,24⟩ ⟨3,-11⟩ 6) (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨186,16⟩ ⟨2,-11⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,12⟩ ⟨-2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-8⟩ ⟨-3,-6⟩ 4))))
private theorem c_13 : checkTwoVarTree true (81920) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨84,26⟩ ⟨0,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,-4⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨-2,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨168,76⟩ ⟨1,-8⟩ 3)))
private theorem c_14 : checkTwoVarTree true (81920) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,10⟩ ⟨178,-12⟩ ⟨0,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,12⟩ ⟨154,16⟩ ⟨3,-7⟩ 5) (.splitY2 (.leaf ⟨0,17⟩ ⟨182,16⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-7⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨100,8⟩ ⟨-1,-4⟩ 3))))
private theorem c_16 : checkTwoVarTree true (114688) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨88,16⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨78,4⟩ ⟨0,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨126,-2⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨0,-7⟩ 3)))
private theorem c_17 : checkTwoVarTree true (114688) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-491520) (753664) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-491520) (753664) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitX2 t_11 t_20
private theorem c_21 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-491520) (753664) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitY2 t_2 t_21
private theorem c_22 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-491520) (753664) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_2 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-425984) (753664) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-9,-27⟩ ⟨0,0⟩ 4)))
private theorem c_24 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-425984) (753664) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-8,-29⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_25 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-425984) (753664) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,8⟩ ⟨188,-28⟩ ⟨-3,-3⟩ 4) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,3⟩ ⟨26,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,3⟩ ⟨34,-4⟩ ⟨0,0⟩ 3)))
private theorem c_26 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-425984) (753664) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-425984) (753664) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-425984) (753664) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY2 t_23 t_28
private theorem c_29 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-425984) (753664) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitX3 t_22 t_29
private theorem c_30 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-458752) (753664) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_22 c_29
private def t_31 : TwoVarTree := .splitY3 t_1 t_30
private theorem c_31 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-458752) (720896) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_1 c_30
private def t_32 : TwoVarTree := (.leaf ⟨200,-28⟩ ⟨-2,-3⟩ ⟨0,0⟩ 6)
private theorem c_32 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-327680) (720896) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-393216) (720896) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_0 t_33
private theorem c_34 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-393216) (655360) (131072) (131072) t_34 = true := combine_splitY3 (by decide) c_0 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-393216) (589824) (131072) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_36 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-458752) (688128) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨2,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨48,0⟩ ⟨-1,-98⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,11⟩ ⟨144,-16⟩ ⟨1,-6⟩ 3) (.leaf ⟨1,19⟩ ⟨112,0⟩ ⟨2,-3⟩ 3))))))))
private theorem c_37 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-491520) (753664) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,64⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-5,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_38 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-425984) (753664) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-458752) (753664) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-458752) (720896) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_41 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-327680) (720896) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-393216) (720896) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_35 t_42
private theorem c_43 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-393216) (655360) (131072) (131072) t_43 = true := combine_splitY3 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-393216) (589824) (131072) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-458752) (688128) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-10,-55⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨132,2⟩ ⟨1,-8⟩ 3))))) (.splitY3 (.splitX3 (.leaf ⟨1,13⟩ ⟨172,0⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨-1,-4⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨206,22⟩ ⟨3,-12⟩ 4)) (.splitX2 (.leaf ⟨-1,11⟩ ⟨126,12⟩ ⟨1,-5⟩ 6) (.leaf ⟨1,13⟩ ⟨160,-16⟩ ⟨1,-8⟩ 3)))))
private theorem c_46 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-491520) (753664) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,21⟩ ⟨148,0⟩ ⟨4,-7⟩ 3) (.leaf ⟨3,21⟩ ⟨160,0⟩ ⟨4,-7⟩ 3)) (.leaf ⟨0,8⟩ ⟨172,-32⟩ ⟨-1,-6⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨3,13⟩ ⟨188,-24⟩ ⟨0,-9⟩ 4) (.leaf ⟨3,26⟩ ⟨156,-16⟩ ⟨4,-9⟩ 5))))
private theorem c_47 : checkTwoVarTree true (180224) (860160) (16384) (8192) (-491520) (753664) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,5⟩ ⟨190,2⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨35,4⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,25⟩ ⟨218,-16⟩ ⟨6,-15⟩ 4) (.leaf ⟨3,21⟩ ⟨168,-16⟩ ⟨4,-8⟩ 4)) (.splitX2 (.leaf ⟨0,16⟩ ⟨188,-16⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨152,-16⟩ ⟨-1,-6⟩ 3))))
private theorem c_48 : checkTwoVarTree true (180224) (876544) (16384) (8192) (-491520) (753664) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-491520) (753664) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-9,-53⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-9,-52⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,21⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨60,-4⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,8⟩ ⟨180,-8⟩ ⟨-1,-7⟩ 3)) (.leaf ⟨1,21⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,25⟩ ⟨152,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨1,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_51 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-425984) (753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-458752) (753664) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_45 t_52
private theorem c_53 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-458752) (720896) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_45 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨192,8⟩ ⟨0,-3⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_54 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-458752) (688128) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨122,-16⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨-1,-2⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,32⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,8⟩ ⟨146,4⟩ ⟨2,-7⟩ 3)) (.splitX2 (.leaf ⟨-1,11⟩ ⟨140,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨74,-4⟩ ⟨-1,-2⟩ 3))))
private theorem c_55 : checkTwoVarTree true (147456) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨35,4⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨144,-2⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨84,-16⟩ ⟨-1,-2⟩ 3)))
private theorem c_56 : checkTwoVarTree true (147456) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨75,8⟩ ⟨0,-2⟩ 6) (.splitX3 (.leaf ⟨1,2⟩ ⟨160,4⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨30,4⟩ ⟨0,-1⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨93,4⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨190,16⟩ ⟨0,-5⟩ 2))))
private theorem c_58 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-491520) (753664) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨140,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,12⟩ ⟨136,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,6⟩ ⟨41,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨38,-4⟩ ⟨0,0⟩ 3)))
private theorem c_60 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-425984) (753664) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-458752) (753664) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-458752) (720896) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitY2 t_53 t_62
private theorem c_63 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-458752) (720896) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_53 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,42⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,43⟩ ⟨170,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_64 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-458752) (688128) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-2⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-5⟩ 3))) (.leaf ⟨-1,20⟩ ⟨112,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨144,-2⟩ ⟨-1,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨3,21⟩ ⟨182,-16⟩ ⟨3,-9⟩ 3) (.leaf ⟨1,4⟩ ⟨120,4⟩ ⟨1,-5⟩ 3))))
private theorem c_65 : checkTwoVarTree true (212992) (860160) (16384) (8192) (-491520) (753664) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.leaf ⟨-1,42⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨-1,22⟩ ⟨214,-4⟩ ⟨5,-11⟩ 4) (.leaf ⟨-1,9⟩ ⟨204,16⟩ ⟨3,-8⟩ 2)) (.leaf ⟨0,2⟩ ⟨128,-4⟩ ⟨-1,-3⟩ 6)))
private theorem c_66 : checkTwoVarTree true (212992) (876544) (16384) (8192) (-491520) (753664) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-491520) (753664) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,23⟩ ⟨196,-28⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,7⟩ ⟨140,-4⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨2,6⟩ ⟨132,-8⟩ ⟨1,-5⟩ 3) (.leaf ⟨1,3⟩ ⟨54,4⟩ ⟨1,-2⟩ 2)))) (.splitY3 (.leaf ⟨1,12⟩ ⟨50,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,7⟩ ⟨218,0⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨0,-3⟩ 3))))
private theorem c_68 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-491520) (753664) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨15,-1⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨4,41⟩ ⟨150,-24⟩ ⟨0,0⟩ 6) (.leaf ⟨1,12⟩ ⟨60,-12⟩ ⟨0,0⟩ 3)))
private theorem c_70 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-425984) (753664) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-458752) (753664) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-458752) (720896) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,3⟩ ⟨43,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,7⟩ ⟨176,8⟩ ⟨0,0⟩ 3))
private theorem c_73 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-458752) (688128) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨172,-32⟩ ⟨-1,-3⟩ 4) (.splitX3 (.leaf ⟨-1,7⟩ ⟨110,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,-3⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨51,-4⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,12⟩ ⟨144,-16⟩ ⟨1,-3⟩ 4)))
private theorem c_74 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨172,-14⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,4⟩ ⟨172,-16⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨0,-3⟩ 6))
private theorem c_75 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-491520) (753664) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨-2,-3⟩ 4) (.leaf ⟨-5,11⟩ ⟨156,42⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,12⟩ ⟨152,-32⟩ ⟨0,0⟩ 4))
private theorem c_77 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-425984) (753664) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-458752) (753664) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY3 t_73 t_78
private theorem c_79 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-458752) (720896) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY2 t_72 t_79
private theorem c_80 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-458752) (720896) (65536) (65536) t_80 = true := combine_splitY2 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitX2 t_63 t_80
private theorem c_81 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-458752) (720896) (65536) (65536) t_81 = true := combine_splitX2 (by decide) c_63 c_80
private def t_82 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,3⟩ ⟨176,12⟩ ⟨0,0⟩ 3)))))
private theorem c_82 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-327680) (720896) (65536) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-393216) (720896) (131072) (65536) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_44 t_83
private theorem c_84 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-393216) (655360) (131072) (131072) t_84 = true := combine_splitY3 (by decide) c_44 c_83
private def t_85 : TwoVarTree := .splitY2 t_43 t_84
private theorem c_85 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-393216) (655360) (131072) (131072) t_85 = true := combine_splitY2 (by decide) c_43 c_84
private def t_86 : TwoVarTree := .splitX2 t_34 t_85
private theorem c_86 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-393216) (655360) (131072) (131072) t_86 = true := combine_splitX2 (by decide) c_34 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-393216) (589824) (131072) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_88 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-458752) (688128) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨59,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-2,6⟩ ⟨212,76⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,1⟩ ⟨29,-2⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨-1,7⟩ ⟨142,4⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,6⟩ ⟨164,64⟩ ⟨1,-4⟩ 6)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-491520) (753664) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.leaf ⟨1,5⟩ ⟨160,-90⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,3⟩ ⟨184,-50⟩ ⟨0,0⟩ 3))
private theorem c_90 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-425984) (753664) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-458752) (753664) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨204,-86⟩ ⟨1,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨200,-28⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,2⟩ ⟨176,-84⟩ ⟨0,0⟩ 3)))
private theorem c_93 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX3 (.leaf ⟨32,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-15,-55⟩ ⟨0,0⟩ 4))
private theorem c_95 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-458752) (688128) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-7⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,54⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-8⟩ 3))) (.leaf ⟨0,1⟩ ⟨19,-2⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨0,-7⟩ 5)) (.leaf ⟨0,0⟩ ⟨204,22⟩ ⟨-1,-3⟩ 3)))
private theorem c_96 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-491520) (753664) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.leaf ⟨0,3⟩ ⟨176,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨184,-72⟩ ⟨0,0⟩ 3))
private theorem c_97 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-425984) (753664) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-458752) (753664) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY3 t_95 t_98
private theorem c_99 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitY3 (.leaf ⟨-4,5⟩ ⟨200,36⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-26⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨208,0⟩ ⟨0,0⟩ 3)))
private theorem c_100 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_94 t_101
private theorem c_102 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-458752) (720896) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_94 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.leaf ⟨-4,5⟩ ⟨204,20⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-2,1⟩ ⟨204,76⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,7⟩ ⟨120,16⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.leaf ⟨-5,7⟩ ⟨212,52⟩ ⟨0,0⟩ 3))))
private theorem c_103 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-327680) (720896) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-393216) (720896) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY3 t_87 t_104
private theorem c_105 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-393216) (655360) (131072) (131072) t_105 = true := combine_splitY3 (by decide) c_87 c_104
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-393216) (589824) (131072) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,2⟩ ⟨198,-60⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3))
private theorem c_107 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-458752) (720896) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨-1,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨148,4⟩ ⟨0,0⟩ 2))) (.leaf ⟨-1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 3))
private theorem c_108 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-458752) (720896) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-458752) (720896) (65536) (65536) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_110 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-327680) (720896) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-393216) (720896) (131072) (65536) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY3 t_106 t_111
private theorem c_112 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-393216) (655360) (131072) (131072) t_112 = true := combine_splitY3 (by decide) c_106 c_111
private def t_113 : TwoVarTree := .splitY2 t_105 t_112
private theorem c_113 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-393216) (655360) (131072) (131072) t_113 = true := combine_splitY2 (by decide) c_105 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-393216) (589824) (131072) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,10⟩ ⟨184,44⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨148,-24⟩ ⟨-1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨83,12⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨51,1⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-84⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨204,60⟩ ⟨0,0⟩ 3))))
private theorem c_115 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.leaf ⟨-1,0⟩ ⟨200,84⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨200,68⟩ ⟨0,0⟩ 3)))
private theorem c_116 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨0,-3⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨200,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨200,0⟩ ⟨0,0⟩ 2))))
private theorem c_118 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY3 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-84⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨212,72⟩ ⟨0,0⟩ 2)))
private theorem c_119 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_117 t_120
private theorem c_121 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-458752) (720896) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_117 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨-19,-127⟩ ⟨0,0⟩ 2)) (.leaf ⟨-2,3⟩ ⟨200,28⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨200,0⟩ ⟨0,0⟩ 2)))
private theorem c_122 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-327680) (720896) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-393216) (720896) (131072) (65536) t_123 = true := combine_splitX3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitY3 t_114 t_123
private theorem c_124 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-393216) (655360) (131072) (131072) t_124 = true := combine_splitY3 (by decide) c_114 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-393216) (589824) (131072) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨212,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨212,84⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,2⟩ ⟨212,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_126 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-458752) (720896) (65536) (65536) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX2 (.leaf ⟨-3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_127 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-327680) (720896) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-393216) (720896) (131072) (65536) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitY3 t_125 t_128
private theorem c_129 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-393216) (655360) (131072) (131072) t_129 = true := combine_splitY3 (by decide) c_125 c_128
private def t_130 : TwoVarTree := .splitY2 t_124 t_129
private theorem c_130 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-393216) (655360) (131072) (131072) t_130 = true := combine_splitY2 (by decide) c_124 c_129
private def t_131 : TwoVarTree := .splitX2 t_113 t_130
private theorem c_131 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-393216) (655360) (131072) (131072) t_131 = true := combine_splitX2 (by decide) c_113 c_130
private def t_132 : TwoVarTree := .splitY2 t_86 t_131
private theorem c_132 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-393216) (655360) (131072) (131072) t_132 = true := combine_splitY2 (by decide) c_86 c_131

def s3_tree_273 : TwoVarTree := t_132
theorem s3_cert_273 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-393216) (655360) (131072) (131072) s3_tree_273 = true := c_132

end DualSmale
