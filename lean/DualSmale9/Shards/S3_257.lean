import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,14⟩ ⟨218,-18⟩ ⟨6,-11⟩ 2))) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,9⟩ ⟨218,18⟩ ⟨5,-9⟩ 2) (.leaf ⟨-1,3⟩ ⟨154,14⟩ ⟨2,-5⟩ 4)))))) .skip)))) .skip))) .skip)
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-655360) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-720896) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨182,8⟩ ⟨4,-13⟩ 3) (.leaf ⟨1,1⟩ ⟨164,0⟩ ⟨3,-11⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨114,18⟩ ⟨7,-9⟩ 5) (.leaf ⟨1,1⟩ ⟨160,56⟩ ⟨7,-9⟩ 3)))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨122,16⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨184,52⟩ ⟨5,-10⟩ 5))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨192,14⟩ ⟨3,-9⟩ 4) (.leaf ⟨0,1⟩ ⟨126,34⟩ ⟨3,-5⟩ 3)))))) .skip))
private theorem c_2 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-622592) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨46,3⟩ ⟨0,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨84,10⟩ ⟨0,-4⟩ 3)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨124,-12⟩ ⟨-1,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨-1,-6⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-557056) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨138,18⟩ ⟨2,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨160,26⟩ ⟨2,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨67,10⟩ ⟨0,-2⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨78,24⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨204,82⟩ ⟨1,-4⟩ 3)))
private theorem c_4 : checkTwoVarTree true (16384) (966656) (16384) (16384) (-557056) (802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨110,4⟩ ⟨2,-5⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨78,6⟩ ⟨2,-5⟩ 2))) (.leaf ⟨0,0⟩ ⟨76,14⟩ ⟨0,-3⟩ 4)) (.splitX3 (.leaf ⟨0,2⟩ ⟨154,0⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨68,7⟩ ⟨0,-2⟩ 3)))
private theorem c_5 : checkTwoVarTree true (49152) (966656) (16384) (16384) (-557056) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-557056) (802816) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-557056) (802816) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨198,-18⟩ ⟨-2,-7⟩ 5))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨104,48⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨148,2⟩ ⟨-1,-7⟩ 4))))))
private theorem c_8 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-557056) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-557056) (819200) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨190,22⟩ ⟨3,-11⟩ 3) (.leaf ⟨0,1⟩ ⟨204,44⟩ ⟨2,-11⟩ 3)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨200,8⟩ ⟨2,-11⟩ 2) (.leaf ⟨0,1⟩ ⟨140,48⟩ ⟨3,-7⟩ 3)))))
private theorem c_10 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-557056) (802816) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨204,32⟩ ⟨3,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨104,8⟩ ⟨1,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨136,24⟩ ⟨1,-6⟩ 5)) (.splitX3 (.leaf ⟨0,1⟩ ⟨130,8⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,-6⟩ 3)))
private theorem c_11 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-557056) (802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨162,0⟩ ⟨3,-9⟩ 4) (.leaf ⟨0,8⟩ ⟨170,12⟩ ⟨7,-10⟩ 3)) (.leaf ⟨0,0⟩ ⟨132,4⟩ ⟨1,-6⟩ 5)) (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨0,-5⟩ 4))
private theorem c_12 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-557056) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-557056) (802816) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-557056) (802816) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨140,0⟩ ⟨4,-7⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨39,0⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨75,-10⟩ ⟨0,-4⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨98,8⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨136,52⟩ ⟨4,-8⟩ 3)) (.leaf ⟨0,1⟩ ⟨112,2⟩ ⟨1,-6⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-557056) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-557056) (819200) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-557056) (819200) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitX3 t_2 t_17
private theorem c_18 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (819200) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_2 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (884736) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (851968) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_1 t_20
private theorem c_21 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-655360) (851968) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_1 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-38⟩ ⟨8,-13⟩ 6) (.leaf ⟨0,1⟩ ⟨212,-24⟩ ⟨0,0⟩ 8)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,-4⟩ ⟨7,-10⟩ 2)) .skip) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_22 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-720896) (851968) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨146,14⟩ ⟨4,-6⟩ 3))) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨218,34⟩ ⟨7,-10⟩ 3)) .skip) (.leaf ⟨0,1⟩ ⟨212,-24⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨192,-48⟩ ⟨0,0⟩ 8)))) .skip))
private theorem c_23 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-720896) (851968) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-720896) (851968) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨90,-16⟩ ⟨1,-7⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨82,0⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨52,-12⟩ ⟨1,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨74,-3⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨130,-18⟩ ⟨2,-9⟩ 7))))
private theorem c_25 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-622592) (819200) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨114,0⟩ ⟨0,-3⟩ 5)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨118,18⟩ ⟨5,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨36,-8⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨68,-16⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨62,0⟩ ⟨1,-2⟩ 3)))))
private theorem c_26 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-622592) (819200) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨66,5⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨34,4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨206,24⟩ ⟨2,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨71,0⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,86⟩ ⟨1,-4⟩ 3)))
private theorem c_28 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨192,22⟩ ⟨0,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨156,6⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨13,-3⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,58⟩ ⟨2,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨66,-2⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨67,9⟩ ⟨0,-2⟩ 4)))
private theorem c_29 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_27 t_30
private theorem c_31 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨0,-1⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨73,8⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨116,-20⟩ ⟨-1,-7⟩ 5))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨3,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨77,6⟩ ⟨0,-3⟩ 3)) .skip))))
private theorem c_32 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨62,-15⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨138,-18⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨194,-26⟩ ⟨1,-3⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,-4⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨68,-8⟩ ⟨0,-1⟩ 5)))
private theorem c_34 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-589824) (819200) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨148,-12⟩ ⟨6,-9⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨98,-18⟩ ⟨3,-5⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,46⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨3,-2⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))))
private theorem c_35 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-589824) (884736) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨204,18⟩ ⟨5,-10⟩ 2)) (.leaf ⟨0,1⟩ ⟨204,4⟩ ⟨2,-9⟩ 5)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨66,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨154,-6⟩ ⟨3,-8⟩ 3)) (.leaf ⟨0,1⟩ ⟨184,-16⟩ ⟨1,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨62,0⟩ ⟨1,-2⟩ 4))))
private theorem c_38 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-622592) (819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨188,-54⟩ ⟨1,-8⟩ 6) (.leaf ⟨0,1⟩ ⟨156,12⟩ ⟨1,-4⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨7,-10⟩ 4) (.leaf ⟨0,1⟩ ⟨184,-24⟩ ⟨1,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨134,16⟩ ⟨5,-8⟩ 3))))
private theorem c_39 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-622592) (819200) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨69,2⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨0,2⟩ ⟨138,6⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨176,50⟩ ⟨2,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-66⟩ ⟨-1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,-6⟩ 5)))
private theorem c_41 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨112,48⟩ ⟨3,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨74,1⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-28⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨70,-1⟩ ⟨0,-2⟩ 6)))
private theorem c_42 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨112,20⟩ ⟨2,-7⟩ 6) (.leaf ⟨0,1⟩ ⟨75,-13⟩ ⟨0,-5⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨46,0⟩ ⟨1,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨146,42⟩ ⟨2,-7⟩ 4)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,-7⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨152,-8⟩ ⟨1,-6⟩ 4) .skip))))
private theorem c_45 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨176,-48⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨50,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-32⟩ ⟨1,-5⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨150,44⟩ ⟨2,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨148,-24⟩ ⟨0,-1⟩ 4)))
private theorem c_47 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-589824) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨200,-14⟩ ⟨7,-10⟩ 8) (.leaf ⟨0,1⟩ ⟨200,-84⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨69,-7⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))))
private theorem c_48 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-589824) (884736) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitX2 t_37 t_50
private theorem c_51 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-589824) (851968) (65536) (65536) t_51 = true := combine_splitX2 (by decide) c_37 c_50
private def t_52 : TwoVarTree := .splitX3 t_24 t_51
private theorem c_52 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-655360) (851968) (131072) (65536) t_52 = true := combine_splitX3 (by decide) c_24 c_51
private def t_53 : TwoVarTree := .splitY2 t_21 t_52
private theorem c_53 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-655360) (851968) (131072) (65536) t_53 = true := combine_splitY2 (by decide) c_21 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-655360) (983040) (131072) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-655360) (917504) (131072) (131072) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (851968) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨218,20⟩ ⟨5,-10⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,4⟩ ⟨154,-28⟩ ⟨2,-6⟩ 3) (.leaf ⟨-1,13⟩ ⟨218,4⟩ ⟨9,-12⟩ 4)) (.leaf ⟨1,3⟩ ⟨154,-30⟩ ⟨2,-6⟩ 3))))) .skip)
private theorem c_57 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-622592) (819200) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,7⟩ ⟨218,-20⟩ ⟨5,-9⟩ 3)) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨212,-14⟩ ⟨2,-7⟩ 5) (.leaf ⟨0,1⟩ ⟨70,-14⟩ ⟨0,-1⟩ 3))))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,9⟩ ⟨218,-4⟩ ⟨5,-7⟩ 3)) .skip)) (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨218,-16⟩ ⟨5,-10⟩ 4) (.leaf ⟨0,7⟩ ⟨218,-10⟩ ⟨5,-9⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨109,1⟩ ⟨1,-3⟩ 6) (.leaf ⟨0,1⟩ ⟨216,4⟩ ⟨1,-5⟩ 4)))))
private theorem c_58 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-622592) (802816) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,1⟩ ⟨218,-88⟩ ⟨1,-11⟩ 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨140,8⟩ ⟨2,-5⟩ 4) (.leaf ⟨-1,3⟩ ⟨218,8⟩ ⟨4,-7⟩ 4))))))
private theorem c_59 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-622592) (835584) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-622592) (819200) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-622592) (819200) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨210,76⟩ ⟨5,-12⟩ 4)) (.leaf ⟨0,1⟩ ⟨174,66⟩ ⟨4,-8⟩ 7))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨96,4⟩ ⟨3,-5⟩ 2))) (.leaf ⟨0,1⟩ ⟨164,32⟩ ⟨2,-7⟩ 4)))
private theorem c_62 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-557056) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨218,8⟩ ⟨3,-12⟩ 2) (.leaf ⟨0,12⟩ ⟨180,-16⟩ ⟨1,-4⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨204,16⟩ ⟨4,-9⟩ 3) (.leaf ⟨1,2⟩ ⟨140,18⟩ ⟨3,-5⟩ 3)) (.leaf ⟨-1,5⟩ ⟨114,16⟩ ⟨2,-3⟩ 4)))
private theorem c_63 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-557056) (802816) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-557056) (802816) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨214,72⟩ ⟨5,-9⟩ 3) (.leaf ⟨1,5⟩ ⟨218,-12⟩ ⟨4,-11⟩ 2)) (.leaf ⟨0,2⟩ ⟨134,2⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-4⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨1,3⟩ ⟨218,-4⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,1⟩ ⟨152,8⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨130,16⟩ ⟨1,-3⟩ 3)))
private theorem c_65 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-557056) (802816) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-557056) (802816) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨110,32⟩ ⟨3,-5⟩ 4)) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,-24⟩ ⟨3,-12⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,8⟩ ⟨186,-12⟩ ⟨5,-14⟩ 4) (.leaf ⟨0,4⟩ ⟨106,-12⟩ ⟨2,-7⟩ 4)) (.leaf ⟨0,1⟩ ⟨128,16⟩ ⟨1,-4⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,4⟩ ⟨152,0⟩ ⟨3,-8⟩ 2) (.leaf ⟨0,2⟩ ⟨154,-16⟩ ⟨1,-7⟩ 2)) (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,-4⟩ 3)))))
private theorem c_67 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-557056) (835584) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-557056) (819200) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,7⟩ ⟨210,12⟩ ⟨4,-8⟩ 2) (.leaf ⟨0,7⟩ ⟨216,10⟩ ⟨4,-8⟩ 2))) (.splitX3 (.leaf ⟨0,7⟩ ⟨218,4⟩ ⟨5,-10⟩ 4) (.leaf ⟨1,2⟩ ⟨156,2⟩ ⟨2,-5⟩ 3)))
private theorem c_69 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-557056) (802816) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,9⟩ ⟨218,6⟩ ⟨5,-8⟩ 3) (.leaf ⟨-1,4⟩ ⟨218,34⟩ ⟨4,-6⟩ 3)) (.leaf ⟨0,4⟩ ⟨176,0⟩ ⟨2,-5⟩ 3)) (.splitX3 (.leaf ⟨0,2⟩ ⟨214,12⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,2⟩ ⟨196,0⟩ ⟨2,-5⟩ 2)))
private theorem c_70 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-557056) (802816) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-557056) (802816) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨118,-4⟩ ⟨2,-5⟩ 3) (.leaf ⟨-1,12⟩ ⟨218,-24⟩ ⟨5,-11⟩ 4))) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,-8⟩ ⟨3,-9⟩ 3))))
private theorem c_72 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-557056) (835584) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-557056) (819200) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨188,32⟩ ⟨2,-5⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,14⟩ ⟨5,-10⟩ 2))) (.leaf ⟨0,8⟩ ⟨186,-8⟩ ⟨5,-10⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨160,-32⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨148,4⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨150,-26⟩ ⟨1,-6⟩ 2))))
private theorem c_74 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨210,8⟩ ⟨2,-5⟩ 3) (.splitX3 (.leaf ⟨1,3⟩ ⟨216,8⟩ ⟨4,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨156,0⟩ ⟨2,-5⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,-2⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨216,-4⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨168,0⟩ ⟨1,-3⟩ 2))))
private theorem c_75 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-557056) (819200) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-557056) (819200) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitX2 t_68 t_77
private theorem c_78 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-557056) (819200) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .splitX3 t_61 t_78
private theorem c_79 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-589824) (819200) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_61 c_78
private def t_80 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨218,-16⟩ ⟨3,-11⟩ 3)))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,6⟩ ⟨174,-32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨134,36⟩ ⟨3,-5⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨218,14⟩ ⟨5,-10⟩ 2)) (.leaf ⟨0,1⟩ ⟨140,8⟩ ⟨2,-5⟩ 3))))) .skip)))
private theorem c_80 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-589824) (884736) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-589824) (851968) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_56 t_81
private theorem c_82 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-655360) (851968) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_56 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,-26⟩ ⟨5,-9⟩ 3)) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨3,-5⟩ 4)) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-60⟩ ⟨1,-5⟩ 5)) (.leaf ⟨0,1⟩ ⟨212,56⟩ ⟨4,-3⟩ 7))) .skip))
private theorem c_83 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-720896) (851968) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨218,-4⟩ ⟨4,-5⟩ 2))) .skip) (.leaf ⟨1,3⟩ ⟨218,-34⟩ ⟨5,-11⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-28⟩ ⟨3,-5⟩ 4) .skip) (.leaf ⟨0,2⟩ ⟨212,-20⟩ ⟨2,-3⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨160,-16⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_84 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-720896) (851968) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-720896) (851968) (65536) (65536) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,4⟩ ⟨5,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨180,-24⟩ ⟨0,-4⟩ 5)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,24⟩ ⟨3,-5⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,2⟩ ⟨5,-9⟩ 2) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,1⟩ ⟨148,8⟩ ⟨3,-5⟩ 5)))
private theorem c_86 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-622592) (819200) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,6⟩ ⟨218,-48⟩ ⟨4,-9⟩ 4) (.leaf ⟨0,2⟩ ⟨162,-26⟩ ⟨1,-5⟩ 3)) (.leaf ⟨1,2⟩ ⟨208,-56⟩ ⟨0,-4⟩ 8)) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨158,-6⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨67,-6⟩ ⟨1,-2⟩ 2)) (.splitX3 (.leaf ⟨1,3⟩ ⟨218,-8⟩ ⟨7,-10⟩ 2) (.leaf ⟨0,1⟩ ⟨172,-24⟩ ⟨1,-4⟩ 4))))
private theorem c_87 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-622592) (819200) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨0,-5⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨184,32⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨0,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,20⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨0,-3⟩ 5)))
private theorem c_89 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,8⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨57,-15⟩ ⟨0,-2⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨1,-4⟩ 4)))
private theorem c_90 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨184,32⟩ ⟨3,-9⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨212,-42⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-20⟩ ⟨0,-7⟩ 4)) (.leaf ⟨0,1⟩ ⟨116,-16⟩ ⟨1,-3⟩ 4))) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨134,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨208,4⟩ ⟨2,-9⟩ 4)) .skip) (.leaf ⟨0,1⟩ ⟨212,-16⟩ ⟨3,-9⟩ 5))))
private theorem c_93 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨80,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-86⟩ ⟨-1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-84⟩ ⟨-1,-2⟩ 3)))
private theorem c_95 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-589824) (819200) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨69,-7⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-82⟩ ⟨0,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_96 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-589824) (884736) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_94 t_97
private theorem c_98 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,-10⟩ ⟨3,-7⟩ 4) (.leaf ⟨1,3⟩ ⟨218,-18⟩ ⟨5,-10⟩ 4)) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨0,2⟩ ⟨218,-18⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,3⟩ ⟨104,0⟩ ⟨0,0⟩ 4)))
private theorem c_99 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨212,-42⟩ ⟨0,-7⟩ 7) (.leaf ⟨0,0⟩ ⟨69,-6⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨74,-15⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-3⟩ 3)))
private theorem c_100 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨212,4⟩ ⟨5,-5⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨1,-4⟩ 5) .skip) (.leaf ⟨0,1⟩ ⟨204,-34⟩ ⟨1,-4⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨68,-15⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨148,-4⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨56,0⟩ ⟨0,0⟩ 3))))
private theorem c_102 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨200,-52⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,-74⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,24⟩ ⟨5,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨200,6⟩ ⟨4,-7⟩ 4))))
private theorem c_104 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX2 t_98 t_105
private theorem c_106 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-589824) (851968) (65536) (65536) t_106 = true := combine_splitX2 (by decide) c_98 c_105
private def t_107 : TwoVarTree := .splitX3 t_85 t_106
private theorem c_107 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-655360) (851968) (131072) (65536) t_107 = true := combine_splitX3 (by decide) c_85 c_106
private def t_108 : TwoVarTree := .splitY2 t_82 t_107
private theorem c_108 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-655360) (851968) (131072) (65536) t_108 = true := combine_splitY2 (by decide) c_82 c_107
private def t_109 : TwoVarTree := .skip
private theorem c_109 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-655360) (983040) (131072) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-655360) (917504) (131072) (131072) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_55 t_110
private theorem c_111 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-655360) (917504) (131072) (131072) t_111 = true := combine_splitX2 (by decide) c_55 c_110
private def t_112 : TwoVarTree := .splitY2 t_0 t_111
private theorem c_112 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) t_112 = true := combine_splitY2 (by decide) c_0 c_111

def s3_tree_257 : TwoVarTree := t_112
theorem s3_cert_257 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) s3_tree_257 = true := c_112

end DualSmale
