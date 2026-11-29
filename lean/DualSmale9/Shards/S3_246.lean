import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,9⟩ ⟨160,-16⟩ ⟨2,-3⟩ 3))) .skip)))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-753664) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-688128) (688128) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨2,4⟩ ⟨162,-18⟩ ⟨0,-9⟩ 2) (.leaf ⟨1,3⟩ ⟨218,-32⟩ ⟨1,-6⟩ 4))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨180,-16⟩ ⟨1,-3⟩ 4)) .skip)))) .skip)
private theorem c_3 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨218,50⟩ ⟨1,-3⟩ 4)) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨-1,5⟩ ⟨109,12⟩ ⟨1,-2⟩ 5)) .skip) (.leaf ⟨0,3⟩ ⟨154,74⟩ ⟨3,-5⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,22⟩ ⟨132,-4⟩ ⟨1,-1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,-14⟩ ⟨-1,-4⟩ 3) .skip) (.leaf ⟨3,40⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,7⟩ ⟨108,0⟩ ⟨1,-1⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,7⟩ ⟨194,-32⟩ ⟨2,-3⟩ 2))) .skip)))))
private theorem c_4 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-688128) (688128) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-688128) (688128) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-720896) (720896) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,-6⟩ ⟨1,-3⟩ 5)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,84⟩ ⟨7,-5⟩ 4))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨150,2⟩ ⟨4,-7⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨154,14⟩ ⟨3,-3⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨156,8⟩ ⟨1,-2⟩ 3))))) .skip))
private theorem c_11 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-753664) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨130,-2⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨210,-18⟩ ⟨1,-3⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,86⟩ ⟨11,-10⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨210,-18⟩ ⟨2,-5⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,26⟩ ⟨5,-5⟩ 2) (.leaf ⟨1,1⟩ ⟨196,-66⟩ ⟨1,-8⟩ 3))) (.leaf ⟨1,2⟩ ⟨204,-56⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,74⟩ ⟨11,-12⟩ 5)))
private theorem c_12 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨134,-2⟩ ⟨3,-4⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨216,46⟩ ⟨6,-5⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,18⟩ ⟨4,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨216,32⟩ ⟨4,-5⟩ 7))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,18⟩ ⟨4,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨204,72⟩ ⟨8,-5⟩ 5)))
private theorem c_13 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨218,10⟩ ⟨6,-7⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-72⟩ ⟨-1,-13⟩ 7) (.splitX3 (.leaf ⟨0,1⟩ ⟨96,8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨200,-8⟩ ⟨1,-3⟩ 3)))) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨4,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨186,18⟩ ⟨2,-3⟩ 5)))
private theorem c_15 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-753664) (688128) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-753664) (688128) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨154,-16⟩ ⟨2,-3⟩ 7) (.leaf ⟨1,2⟩ ⟨144,-24⟩ ⟨2,-3⟩ 7)) (.leaf ⟨0,1⟩ ⟨160,86⟩ ⟨3,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨154,-26⟩ ⟨2,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨154,-30⟩ ⟨2,-4⟩ 5)))) (.splitY3 (.leaf ⟨1,2⟩ ⟨200,52⟩ ⟨5,-5⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨214,-30⟩ ⟨4,-7⟩ 6) (.leaf ⟨0,1⟩ ⟨124,32⟩ ⟨3,-5⟩ 6))))
private theorem c_17 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨208,-8⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨154,-2⟩ ⟨3,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨210,48⟩ ⟨4,-3⟩ 2)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨4,-5⟩ 4))) (.splitY3 (.leaf ⟨1,2⟩ ⟨216,38⟩ ⟨4,-3⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,-38⟩ ⟨2,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨212,28⟩ ⟨4,-5⟩ 2))))
private theorem c_18 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨208,44⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨136,-8⟩ ⟨1,-2⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨4,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨194,-66⟩ ⟨2,-4⟩ 2)))
private theorem c_20 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-753664) (688128) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-753664) (688128) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-753664) (688128) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY2 t_11 t_22
private theorem c_23 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-753664) (688128) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_11 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨146,-18⟩ ⟨2,-4⟩ 4)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨210,54⟩ ⟨5,-5⟩ 3) (.leaf ⟨1,2⟩ ⟨150,-8⟩ ⟨2,-4⟩ 3))) .skip))
private theorem c_24 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-704512) (671744) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨186,-16⟩ ⟨1,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨190,-2⟩ ⟨0,-5⟩ 5)) (.leaf ⟨1,1⟩ ⟨150,18⟩ ⟨3,-5⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨3,7⟩ ⟨218,-14⟩ ⟨5,-9⟩ 4) (.leaf ⟨1,2⟩ ⟨118,0⟩ ⟨2,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,54⟩ ⟨5,-7⟩ 3)))
private theorem c_25 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-671744) (671744) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-688128) (671744) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨2,3⟩ ⟨192,-6⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨204,-64⟩ ⟨0,-5⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨126,6⟩ ⟨2,-3⟩ 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,38⟩ ⟨4,-7⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨170,62⟩ ⟨4,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨46,-6⟩ ⟨0,-2⟩ 6))))
private theorem c_27 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-688128) (671744) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-688128) (671744) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨190,-48⟩ ⟨1,-8⟩ 4) (.splitY2 (.leaf ⟨2,3⟩ ⟨188,4⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,1⟩ ⟨204,-64⟩ ⟨0,-8⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨2,3⟩ ⟨218,-20⟩ ⟨5,-9⟩ 3) (.leaf ⟨1,3⟩ ⟨164,-16⟩ ⟨2,-4⟩ 5)))))
private theorem c_29 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-704512) (704512) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨176,-32⟩ ⟨1,-7⟩ 6)) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨218,-32⟩ ⟨5,-12⟩ 3)) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨134,8⟩ ⟨3,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨172,-24⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,32⟩ ⟨5,-10⟩ 3) (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_30 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-671744) (704512) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-688128) (704512) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-688128) (688128) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨134,-16⟩ ⟨2,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨194,-32⟩ ⟨0,-7⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨82,0⟩ ⟨1,-1⟩ 4)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨3,5⟩ ⟨164,-16⟩ ⟨2,-4⟩ 3) (.leaf ⟨1,4⟩ ⟨162,2⟩ ⟨3,-5⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,66⟩ ⟨4,-5⟩ 4)) (.splitY2 (.leaf ⟨1,4⟩ ⟨128,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨162,90⟩ ⟨4,-3⟩ 5))))
private theorem c_33 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-688128) (671744) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,2⟩ ⟨210,14⟩ ⟨4,-6⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨170,12⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨150,12⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨168,72⟩ ⟨4,-3⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨93,-4⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨218,-48⟩ ⟨1,-5⟩ 3))))
private theorem c_34 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-688128) (671744) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-688128) (671744) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨168,-16⟩ ⟨2,-4⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨204,-40⟩ ⟨1,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨118,40⟩ ⟨3,-4⟩ 3)))) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨212,8⟩ ⟨3,-5⟩ 5) (.leaf ⟨1,5⟩ ⟨218,-4⟩ ⟨5,-8⟩ 7)) (.leaf ⟨1,2⟩ ⟨134,-2⟩ ⟨1,-2⟩ 3))))
private theorem c_36 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-704512) (704512) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨84,22⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨218,32⟩ ⟨3,-6⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨218,-18⟩ ⟨5,-7⟩ 5)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨105,25⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨138,48⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,4⟩ ⟨182,18⟩ ⟨4,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨164,-16⟩ ⟨1,-3⟩ 6)))
private theorem c_37 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-671744) (704512) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-688128) (704512) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-688128) (688128) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-688128) (688128) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨174,-8⟩ ⟨0,-3⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨154,-8⟩ ⟨3,-5⟩ 2) (.leaf ⟨0,1⟩ ⟨208,-16⟩ ⟨1,-4⟩ 3))) (.leaf ⟨1,1⟩ ⟨188,-74⟩ ⟨0,-4⟩ 3))
private theorem c_41 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-688128) (688128) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨216,-26⟩ ⟨0,-3⟩ 7) (.leaf ⟨1,1⟩ ⟨216,40⟩ ⟨5,-7⟩ 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨56,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨164,6⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨2,-3⟩ 2))))
private theorem c_42 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-688128) (688128) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-36⟩ ⟨0,-1⟩ 5) (.splitY2 (.leaf ⟨0,1⟩ ⟨60,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_44 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-688128) (688128) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-688128) (688128) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨52,-8⟩ ⟨0,-2⟩ 7) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 2)) (.splitX3 (.leaf ⟨0,1⟩ ⟨208,90⟩ ⟨6,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨60,-10⟩ ⟨0,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 5))
private theorem c_46 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-688128) (688128) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨216,-32⟩ ⟨1,-5⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨180,62⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨176,-32⟩ ⟨1,-3⟩ 3))) (.leaf ⟨0,1⟩ ⟨206,-28⟩ ⟨1,-5⟩ 6))
private theorem c_47 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-688128) (688128) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨1,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨48,-32⟩ ⟨0,-1⟩ 6))
private theorem c_49 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-688128) (688128) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-688128) (688128) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-688128) (688128) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitY2 t_40 t_51
private theorem c_52 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-688128) (688128) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_40 c_51
private def t_53 : TwoVarTree := .splitX3 t_23 t_52
private theorem c_53 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-720896) (688128) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_23 c_52
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-12⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨152,-16⟩ ⟨1,-4⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨192,-64⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨200,-78⟩ ⟨-1,-7⟩ 4)))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨4,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨118,32⟩ ⟨3,-5⟩ 4))) (.splitY2 (.leaf ⟨1,2⟩ ⟨154,28⟩ ⟨5,-6⟩ 6) (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨5,-8⟩ 3))))) .skip)))
private theorem c_54 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-720896) (753664) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨196,4⟩ ⟨1,-4⟩ 6) (.leaf ⟨0,4⟩ ⟨138,24⟩ ⟨7,-8⟩ 5)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨190,-12⟩ ⟨1,-5⟩ 6))) (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,18⟩ ⟨7,-10⟩ 3) (.leaf ⟨1,1⟩ ⟨180,-90⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨184,-32⟩ ⟨1,-4⟩ 6)))
private theorem c_56 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨154,10⟩ ⟨5,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨6,-11⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,4⟩ ⟨218,-10⟩ ⟨6,-12⟩ 6) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨204,-68⟩ ⟨0,-7⟩ 3))))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,32⟩ ⟨6,-11⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨42,8⟩ ⟨3,-5⟩ 6) (.leaf ⟨0,1⟩ ⟨74,0⟩ ⟨1,-2⟩ 5)))))
private theorem c_57 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-44⟩ ⟨6,-11⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,42⟩ ⟨10,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨216,-70⟩ ⟨5,-11⟩ 3)))
private theorem c_60 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-753664) (753664) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨116,0⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨176,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,6⟩ ⟨4,-6⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨158,18⟩ ⟨4,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨88,0⟩ ⟨0,0⟩ 3)))
private theorem c_61 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-688128) (753664) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-720896) (753664) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-720896) (753664) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨148,-12⟩ ⟨-1,-24⟩ 5)))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨90,6⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,2⟩ ⟨176,16⟩ ⟨3,-6⟩ 4))) .skip)))
private theorem c_64 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨198,32⟩ ⟨4,-5⟩ 3) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨188,16⟩ ⟨4,-6⟩ 4))) (.leaf ⟨0,2⟩ ⟨154,2⟩ ⟨3,-6⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,4⟩ ⟨218,-24⟩ ⟨5,-12⟩ 6) (.leaf ⟨0,1⟩ ⟨100,20⟩ ⟨3,-4⟩ 5))))
private theorem c_65 : checkTwoVarTree true (81920) (991232) (16384) (8192) (-688128) (753664) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨134,24⟩ ⟨3,-5⟩ 6) (.leaf ⟨0,1⟩ ⟨104,-16⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨1,3⟩ ⟨218,-42⟩ ⟨5,-11⟩ 8) (.leaf ⟨0,1⟩ ⟨214,82⟩ ⟨7,-8⟩ 4)))
private theorem c_66 : checkTwoVarTree true (81920) (1007616) (16384) (8192) (-688128) (753664) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨202,-64⟩ ⟨1,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-28⟩ ⟨3,-7⟩ 3)) (.leaf ⟨0,1⟩ ⟨212,78⟩ ⟨5,-5⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨130,28⟩ ⟨4,-6⟩ 3)) (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨-1,-5⟩ 4))))
private theorem c_68 : checkTwoVarTree true (114688) (991232) (16384) (8192) (-688128) (753664) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,18⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨206,-14⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,2⟩ ⟨182,6⟩ ⟨4,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨154,16⟩ ⟨3,-5⟩ 5)))
private theorem c_69 : checkTwoVarTree true (114688) (1007616) (16384) (8192) (-688128) (753664) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨122,8⟩ ⟨3,-5⟩ 5)) .skip) (.leaf ⟨0,1⟩ ⟨216,28⟩ ⟨6,-7⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨5,-7⟩ 3) .skip) (.leaf ⟨0,1⟩ ⟨212,32⟩ ⟨3,-3⟩ 4)))
private theorem c_73 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-753664) (753664) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨188,-8⟩ ⟨2,-5⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨210,66⟩ ⟨7,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨180,-16⟩ ⟨1,-5⟩ 4))) (.leaf ⟨0,1⟩ ⟨88,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨154,-70⟩ ⟨0,-2⟩ 4))
private theorem c_74 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-688128) (753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-720896) (753664) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-720896) (753664) (65536) (32768) t_76 = true := combine_splitY2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitX2 t_63 t_76
private theorem c_77 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-720896) (753664) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_63 c_76
private def t_78 : TwoVarTree := .splitY2 t_54 t_77
private theorem c_78 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-720896) (753664) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_54 c_77
private def t_79 : TwoVarTree := .splitY3 t_53 t_78
private theorem c_79 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-720896) (720896) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_53 c_78
private def t_80 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨3,3⟩ ⟨218,-74⟩ ⟨1,-4⟩ 2) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨186,14⟩ ⟨3,-3⟩ 2)))) .skip)))
private theorem c_80 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-770048) (671744) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,4⟩ ⟨218,-56⟩ ⟨2,-5⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨218,66⟩ ⟨3,-3⟩ 4)) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨116,66⟩ ⟨3,-3⟩ 3) .skip) (.leaf ⟨0,5⟩ ⟨168,8⟩ ⟨2,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨210,-18⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨116,56⟩ ⟨2,-3⟩ 3))) (.splitX2 (.leaf ⟨0,4⟩ ⟨218,-22⟩ ⟨2,-3⟩ 5) (.leaf ⟨0,3⟩ ⟨182,72⟩ ⟨3,-3⟩ 2)))))
private theorem c_81 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-737280) (671744) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-753664) (671744) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨218,-48⟩ ⟨2,-5⟩ 5)) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,-44⟩ ⟨1,-4⟩ 8)) .skip))))
private theorem c_83 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-753664) (704512) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-753664) (688128) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,9⟩ ⟨162,-16⟩ ⟨1,-1⟩ 3)) .skip) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨122,32⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨152,-76⟩ ⟨-1,-2⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,-66⟩ ⟨1,-2⟩ 3))))))
private theorem c_85 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-770048) (671744) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨138,72⟩ ⟨2,-5⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨192,56⟩ ⟨3,-10⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨194,-52⟩ ⟨1,-2⟩ 3))))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,9⟩ ⟨140,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨126,76⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨144,40⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨-2,5⟩ ⟨186,54⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨186,44⟩ ⟨1,-2⟩ 3))))
private theorem c_86 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-737280) (671744) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-753664) (671744) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨128,72⟩ ⟨2,-3⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨142,82⟩ ⟨4,-3⟩ 2))))) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨2,2⟩ ⟨170,-24⟩ ⟨-1,-5⟩ 2) (.leaf ⟨0,3⟩ ⟨146,40⟩ ⟨2,-1⟩ 2)) .skip) (.leaf ⟨1,2⟩ ⟨212,-76⟩ ⟨1,-3⟩ 8)))))
private theorem c_88 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-753664) (704512) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-753664) (688128) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_84 t_89
private theorem c_90 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-753664) (688128) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_84 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨154,22⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,4⟩ ⟨214,-32⟩ ⟨2,-5⟩ 4)) (.leaf ⟨4,8⟩ ⟨218,-76⟩ ⟨3,-6⟩ 3))) (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨182,-10⟩ ⟨1,-5⟩ 2)) (.leaf ⟨0,5⟩ ⟨194,-2⟩ ⟨1,-4⟩ 5)) .skip) (.leaf ⟨0,3⟩ ⟨146,26⟩ ⟨1,-3⟩ 4)))
private theorem c_91 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-704512) (671744) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨140,-16⟩ ⟨2,-3⟩ 4) (.leaf ⟨3,5⟩ ⟨212,-90⟩ ⟨0,-4⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨-1,5⟩ ⟨198,22⟩ ⟨2,-3⟩ 7) (.leaf ⟨-1,5⟩ ⟨202,34⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨190,90⟩ ⟨3,-2⟩ 3)))
private theorem c_92 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-671744) (671744) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-688128) (671744) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨4,9⟩ ⟨218,-68⟩ ⟨3,-6⟩ 6) (.leaf ⟨2,3⟩ ⟨78,-42⟩ ⟨0,-2⟩ 2)) (.splitY2 (.leaf ⟨0,4⟩ ⟨166,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨154,24⟩ ⟨1,-3⟩ 3)))
private theorem c_94 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-688128) (671744) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (671744) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨218,-42⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨100,50⟩ ⟨2,-3⟩ 4)) (.leaf ⟨0,1⟩ ⟨136,62⟩ ⟨3,-3⟩ 6)) (.splitY2 (.leaf ⟨2,2⟩ ⟨218,-46⟩ ⟨1,-5⟩ 3) (.leaf ⟨2,1⟩ ⟨218,10⟩ ⟨4,-7⟩ 2))))
private theorem c_96 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-704512) (704512) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨168,60⟩ ⟨3,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨138,50⟩ ⟨2,-3⟩ 2) .skip) (.leaf ⟨-1,10⟩ ⟨200,24⟩ ⟨4,-3⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨1,10⟩ ⟨218,-22⟩ ⟨4,-5⟩ 5) (.splitX2 (.leaf ⟨0,2⟩ ⟨170,-40⟩ ⟨0,-3⟩ 3) (.leaf ⟨-1,7⟩ ⟨204,-16⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨0,8⟩ ⟨218,18⟩ ⟨5,-5⟩ 2) (.leaf ⟨-1,5⟩ ⟨214,16⟩ ⟨3,-3⟩ 3))))
private theorem c_97 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-671744) (704512) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (704512) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY3 t_95 t_98
private theorem c_99 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (688128) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨218,54⟩ ⟨3,-4⟩ 2) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨188,0⟩ ⟨2,-2⟩ 3)))) (.leaf ⟨1,1⟩ ⟨152,-2⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,9⟩ ⟨218,-4⟩ ⟨3,-3⟩ 6)) (.splitY2 (.splitX3 (.leaf ⟨-2,6⟩ ⟨218,50⟩ ⟨1,-4⟩ 8) (.leaf ⟨-2,3⟩ ⟨198,72⟩ ⟨1,-2⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨160,68⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨218,0⟩ ⟨0,-3⟩ 3))))
private theorem c_100 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-688128) (671744) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨182,64⟩ ⟨2,-3⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-2,7⟩ ⟨218,22⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,3⟩ ⟨218,-70⟩ ⟨1,-4⟩ 2))) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨84,-14⟩ ⟨1,-3⟩ 3)))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨218,10⟩ ⟨3,-4⟩ 3) .skip) (.leaf ⟨-1,5⟩ ⟨214,22⟩ ⟨1,-3⟩ 5)) (.splitY2 (.leaf ⟨1,3⟩ ⟨218,14⟩ ⟨1,-4⟩ 3) (.leaf ⟨-1,4⟩ ⟨218,20⟩ ⟨1,-3⟩ 3))))
private theorem c_101 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-688128) (704512) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨154,22⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨212,36⟩ ⟨3,-3⟩ 6)) (.leaf ⟨1,0⟩ ⟨154,-6⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨1,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,1⟩ ⟨218,-52⟩ ⟨2,-4⟩ 2) (.leaf ⟨-1,3⟩ ⟨106,4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,8⟩ ⟨162,-8⟩ ⟨1,-1⟩ 2))) (.leaf ⟨-1,3⟩ ⟨218,40⟩ ⟨1,-2⟩ 3)))
private theorem c_103 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-688128) (688128) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-688128) (688128) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX2 t_99 t_104
private theorem c_105 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-688128) (688128) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX3 t_90 t_105
private theorem c_106 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (688128) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_90 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-753664) (753664) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨170,24⟩ ⟨5,-6⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨214,56⟩ ⟨4,-3⟩ 7)) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,32⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨154,-12⟩ ⟨1,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨168,64⟩ ⟨4,-3⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,-18⟩ ⟨1,-5⟩ 5) (.leaf ⟨2,1⟩ ⟨218,18⟩ ⟨5,-7⟩ 2)))))
private theorem c_108 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (737280) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,-10⟩ ⟨3,-6⟩ 2)) (.leaf ⟨0,2⟩ ⟨90,-14⟩ ⟨1,-2⟩ 6))) .skip))))
private theorem c_109 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (770048) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (753664) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,58⟩ ⟨3,-3⟩ 2) .skip) (.leaf ⟨1,1⟩ ⟨206,-40⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,5⟩ ⟨210,-34⟩ ⟨1,-4⟩ 5))) (.splitY2 (.leaf ⟨1,3⟩ ⟨214,2⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨218,18⟩ ⟨2,-3⟩ 4))))
private theorem c_111 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-704512) (737280) (16384) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,-22⟩ ⟨0,-3⟩ 7))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨216,20⟩ ⟨1,-3⟩ 4)) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨214,38⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨93,-4⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,7⟩ ⟨218,-54⟩ ⟨2,-4⟩ 6) (.leaf ⟨0,1⟩ ⟨212,10⟩ ⟨2,-3⟩ 4))))
private theorem c_112 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-671744) (737280) (16384) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-688128) (737280) (32768) (16384) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨212,-90⟩ ⟨1,-7⟩ 3)) (.leaf ⟨0,1⟩ ⟨48,10⟩ ⟨1,-1⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨1,5⟩ ⟨202,-16⟩ ⟨2,-3⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨214,-6⟩ ⟨0,-3⟩ 4)))))
private theorem c_114 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-688128) (770048) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-688128) (753664) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX2 t_110 t_115
private theorem c_116 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-688128) (753664) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_110 c_115
private def t_117 : TwoVarTree := .splitX3 t_107 t_116
private theorem c_117 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (753664) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_107 c_116
private def t_118 : TwoVarTree := .splitY3 t_106 t_117
private theorem c_118 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_106 c_117
private def t_119 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨218,-46⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,2⟩ ⟨154,-10⟩ ⟨2,-3⟩ 4)) (.splitY3 (.leaf ⟨0,1⟩ ⟨88,8⟩ ⟨1,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨218,-48⟩ ⟨2,-5⟩ 6)))
private theorem c_119 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨218,-18⟩ ⟨3,-5⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨212,-68⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨150,76⟩ ⟨4,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨73,1⟩ ⟨1,-1⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨142,30⟩ ⟨1,-4⟩ 5) (.splitX2 (.leaf ⟨-1,3⟩ ⟨216,22⟩ ⟨2,-3⟩ 4) (.leaf ⟨-1,3⟩ ⟨218,26⟩ ⟨2,-2⟩ 3)))))
private theorem c_120 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨90,-38⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨72,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨154,14⟩ ⟨1,-3⟩ 8))
private theorem c_122 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_123 = true := combine_splitX3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨154,-34⟩ ⟨3,-7⟩ 5)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨172,68⟩ ⟨4,-3⟩ 4)) .skip)))
private theorem c_124 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨198,-10⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨166,-2⟩ ⟨2,-5⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨196,-48⟩ ⟨0,-4⟩ 5))) (.splitY3 (.leaf ⟨1,5⟩ ⟨218,-30⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨4,-7⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨-1,5⟩ ⟨206,64⟩ ⟨5,-3⟩ 5) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,0⟩ ⟨3,-6⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨1,-3⟩ 3)))
private theorem c_125 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY3 t_123 t_126
private theorem c_127 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_127 = true := combine_splitY3 (by decide) c_123 c_126
private def t_128 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨218,-8⟩ ⟨1,-9⟩ 5) (.leaf ⟨0,1⟩ ⟨42,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨46,-4⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨93,-11⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨152,-12⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨1,-2⟩ 3)))
private theorem c_128 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-720896) (688128) (65536) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-42⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,1⟩ ⟨172,-16⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨212,64⟩ ⟨5,-3⟩ 6) (.leaf ⟨0,1⟩ ⟨204,-40⟩ ⟨1,-2⟩ 4))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨38,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨164,-22⟩ ⟨2,-5⟩ 5)) (.leaf ⟨0,1⟩ ⟨72,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨46,-2⟩ ⟨0,0⟩ 6)))
private theorem c_129 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-720896) (753664) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY3 t_128 t_129
private theorem c_130 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_130 = true := combine_splitY3 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitY2 t_127 t_130
private theorem c_131 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_127 c_130
private def t_132 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,9⟩ ⟨170,-16⟩ ⟨1,-1⟩ 8) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨168,10⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,2⟩ ⟨162,10⟩ ⟨0,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨156,86⟩ ⟨3,-4⟩ 4))) (.leaf ⟨0,1⟩ ⟨154,34⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨1,2⟩ ⟨184,-56⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨210,8⟩ ⟨1,-3⟩ 7)))
private theorem c_132 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨218,4⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨218,-24⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,32⟩ ⟨1,-3⟩ 3))
private theorem c_133 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX3 t_132 t_133
private theorem c_134 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_134 = true := combine_splitX3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨136,34⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨118,14⟩ ⟨1,-3⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨168,68⟩ ⟨3,-3⟩ 5) .skip)) (.splitY2 (.leaf ⟨0,3⟩ ⟨122,-16⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,1⟩ ⟨200,80⟩ ⟨4,-3⟩ 7)))
private theorem c_135 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨214,30⟩ ⟨2,-3⟩ 3) (.leaf ⟨-1,3⟩ ⟨218,28⟩ ⟨3,-4⟩ 3)) (.leaf ⟨1,3⟩ ⟨60,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,18⟩ ⟨4,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨93,-9⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,7⟩ ⟨218,-20⟩ ⟨4,-5⟩ 3) (.leaf ⟨0,3⟩ ⟨214,-36⟩ ⟨0,-2⟩ 5)) (.leaf ⟨0,3⟩ ⟨218,-58⟩ ⟨0,-3⟩ 4)))
private theorem c_136 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX3 t_135 t_136
private theorem c_137 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_137 = true := combine_splitX3 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitY3 t_134 t_137
private theorem c_138 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_138 = true := combine_splitY3 (by decide) c_134 c_137
private def t_139 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨204,-28⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨214,-50⟩ ⟨-1,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨148,-44⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨56,0⟩ ⟨0,0⟩ 3))))
private theorem c_139 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY2 t_138 t_139
private theorem c_140 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_140 = true := combine_splitY2 (by decide) c_138 c_139
private def t_141 : TwoVarTree := .splitX2 t_131 t_140
private theorem c_141 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-720896) (720896) (65536) (65536) t_141 = true := combine_splitX2 (by decide) c_131 c_140
private def t_142 : TwoVarTree := .splitY2 t_118 t_141
private theorem c_142 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-720896) (720896) (65536) (65536) t_142 = true := combine_splitY2 (by decide) c_118 c_141
private def t_143 : TwoVarTree := .splitX2 t_79 t_142
private theorem c_143 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-720896) (720896) (65536) (65536) t_143 = true := combine_splitX2 (by decide) c_79 c_142
private def t_144 : TwoVarTree := .splitY2 t_10 t_143
private theorem c_144 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-720896) (720896) (65536) (65536) t_144 = true := combine_splitY2 (by decide) c_10 c_143

def s3_tree_246 : TwoVarTree := t_144
theorem s3_cert_246 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-720896) (720896) (65536) (65536) s3_tree_246 = true := c_144

end DualSmale
