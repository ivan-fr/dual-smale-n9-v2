import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨214,0⟩ ⟨1,-8⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨148,20⟩ ⟨3,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨148,2⟩ ⟨2,-7⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-8⟩ ⟨1,-10⟩ 3)))
private theorem c_0 : checkTwoVarTree true (16384) (925696) (16384) (8192) (-622592) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨138,20⟩ ⟨1,-4⟩ 5) (.splitY2 (.leaf ⟨1,4⟩ ⟨138,-12⟩ ⟨1,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨204,-28⟩ ⟨1,-8⟩ 2))) (.leaf ⟨0,1⟩ ⟨73,-8⟩ ⟨0,-2⟩ 5)))
private theorem c_1 : checkTwoVarTree true (16384) (942080) (16384) (8192) (-622592) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨180,78⟩ ⟨2,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨172,-16⟩ ⟨0,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨164,-32⟩ ⟨0,-7⟩ 4) (.leaf ⟨3,7⟩ ⟨218,-30⟩ ⟨4,-11⟩ 4)) (.leaf ⟨1,1⟩ ⟨154,32⟩ ⟨3,-6⟩ 3)))
private theorem c_3 : checkTwoVarTree true (49152) (925696) (16384) (8192) (-622592) (688128) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨168,-16⟩ ⟨0,-4⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨152,40⟩ ⟨3,-6⟩ 4) (.leaf ⟨3,8⟩ ⟨218,-36⟩ ⟨4,-10⟩ 3)) (.leaf ⟨0,1⟩ ⟨192,-16⟩ ⟨0,-5⟩ 3)))
private theorem c_4 : checkTwoVarTree true (49152) (942080) (16384) (8192) (-622592) (688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-622592) (688128) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨92,26⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨-1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨192,-4⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-6⟩ ⟨-1,-2⟩ 3)))
private theorem c_7 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-557056) (688128) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨50,-6⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨136,-40⟩ ⟨1,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨1,-5⟩ 2))) (.leaf ⟨0,0⟩ ⟨212,-12⟩ ⟨0,-5⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨50,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨80,6⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨40,-4⟩ ⟨0,-1⟩ 4)))
private theorem c_9 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-622592) (688128) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨176,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨176,-32⟩ ⟨0,0⟩ 5))
private theorem c_10 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-557056) (688128) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-589824) (688128) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨192,62⟩ ⟨3,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨1,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,7⟩ ⟨218,6⟩ ⟨5,-10⟩ 5)) (.leaf ⟨0,4⟩ ⟨146,18⟩ ⟨3,-7⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,-10⟩ ⟨1,-6⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨152,42⟩ ⟨3,-5⟩ 7) (.leaf ⟨0,1⟩ ⟨136,16⟩ ⟨1,-3⟩ 3))))
private theorem c_13 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨216,-18⟩ ⟨1,-5⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨166,-6⟩ ⟨1,-17⟩ 2) (.leaf ⟨0,1⟩ ⟨150,88⟩ ⟨5,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨112,38⟩ ⟨2,-3⟩ 5)) (.leaf ⟨0,4⟩ ⟨176,0⟩ ⟨0,-3⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨172,-32⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨2,5⟩ ⟨190,-40⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨180,-16⟩ ⟨0,-3⟩ 3))))
private theorem c_14 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-622592) (688128) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨41,4⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨50,2⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨44,2⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨107,-6⟩ ⟨0,-2⟩ 3)))
private theorem c_16 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-557056) (688128) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-8⟩ ⟨1,-6⟩ 6)) (.leaf ⟨0,0⟩ ⟨144,-22⟩ ⟨0,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-56⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨218,-28⟩ ⟨1,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨136,-32⟩ ⟨0,-3⟩ 4))) (.splitX2 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,2⟩ ⟨200,-84⟩ ⟨0,0⟩ 4)))
private theorem c_18 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-589824) (688128) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (688128) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨184,-40⟩ ⟨0,-7⟩ 5)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨148,8⟩ ⟨2,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨164,80⟩ ⟨7,-9⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨2,-11⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,4⟩ ⟨112,0⟩ ⟨3,-7⟩ 6) (.leaf ⟨3,8⟩ ⟨218,-20⟩ ⟨5,-14⟩ 3)) (.leaf ⟨1,1⟩ ⟨142,16⟩ ⟨3,-7⟩ 3))))
private theorem c_21 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-622592) (737280) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨116,-24⟩ ⟨1,-6⟩ 2) (.leaf ⟨1,1⟩ ⟨200,64⟩ ⟨7,-10⟩ 2)) (.leaf ⟨0,2⟩ ⟨108,-2⟩ ⟨1,-4⟩ 5)) (.splitX3 (.leaf ⟨0,1⟩ ⟨108,0⟩ ⟨0,-2⟩ 7) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,-6⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨1,3⟩ ⟨144,0⟩ ⟨3,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨168,-16⟩ ⟨0,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨78,16⟩ ⟨1,-2⟩ 3)))
private theorem c_22 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-622592) (737280) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-622592) (737280) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨144,20⟩ ⟨4,-5⟩ 7)) (.leaf ⟨1,2⟩ ⟨176,40⟩ ⟨7,-9⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨184,56⟩ ⟨7,-9⟩ 2) (.leaf ⟨1,5⟩ ⟨218,-8⟩ ⟨6,-14⟩ 4)))))
private theorem c_24 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-638976) (770048) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨202,10⟩ ⟨3,-12⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨54,-16⟩ ⟨1,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨66,-16⟩ ⟨1,-6⟩ 3))) (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨1,-6⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,4⟩ ⟨134,16⟩ ⟨3,-5⟩ 6) (.leaf ⟨1,5⟩ ⟨204,-8⟩ ⟨3,-8⟩ 3)) (.leaf ⟨0,2⟩ ⟨104,16⟩ ⟨3,-5⟩ 3))))
private theorem c_25 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-606208) (770048) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-622592) (770048) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-622592) (753664) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨218,-44⟩ ⟨4,-12⟩ 3)) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨176,18⟩ ⟨3,-8⟩ 5)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨134,40⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨158,88⟩ ⟨5,-4⟩ 3))) .skip))
private theorem c_28 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-638976) (737280) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨2,5⟩ ⟨154,-22⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,6⟩ ⟨166,34⟩ ⟨5,-7⟩ 3)) (.leaf ⟨0,1⟩ ⟨152,62⟩ ⟨3,-5⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨112,16⟩ ⟨3,-5⟩ 2) (.leaf ⟨0,1⟩ ⟨152,80⟩ ⟨5,-6⟩ 5)) (.leaf ⟨0,4⟩ ⟨214,42⟩ ⟨5,-8⟩ 3)))
private theorem c_29 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-606208) (737280) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-622592) (737280) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨154,68⟩ ⟨5,-7⟩ 3) (.leaf ⟨0,3⟩ ⟨124,0⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,1⟩ ⟨142,36⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨208,16⟩ ⟨2,-7⟩ 3)) (.leaf ⟨0,1⟩ ⟨104,32⟩ ⟨2,-3⟩ 3))
private theorem c_31 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-622592) (737280) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,1⟩ ⟨202,-30⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,1⟩ ⟨216,-24⟩ ⟨1,-7⟩ 4)) (.splitX3 (.leaf ⟨0,3⟩ ⟨152,-16⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨44,-13⟩ ⟨0,-1⟩ 3)))
private theorem c_32 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-622592) (737280) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-622592) (737280) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-622592) (737280) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨210,26⟩ ⟨5,-10⟩ 2) (.leaf ⟨0,6⟩ ⟨212,14⟩ ⟨5,-7⟩ 5))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨140,32⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨138,28⟩ ⟨3,-5⟩ 3)))))
private theorem c_35 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-638976) (770048) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨138,16⟩ ⟨3,-5⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨142,16⟩ ⟨2,-7⟩ 5) (.leaf ⟨0,4⟩ ⟨176,20⟩ ⟨3,-6⟩ 3)) (.leaf ⟨0,1⟩ ⟨132,4⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨128,8⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨212,-24⟩ ⟨1,-8⟩ 4))))
private theorem c_36 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-606208) (770048) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-622592) (770048) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-622592) (753664) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-622592) (753664) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨116,12⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨69,-14⟩ ⟨0,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨76,12⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨39,8⟩ ⟨0,-2⟩ 4))))
private theorem c_40 : checkTwoVarTree true (16384) (925696) (16384) (8192) (-557056) (753664) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨162,52⟩ ⟨1,-7⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨116,18⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨144,4⟩ ⟨1,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨37,7⟩ ⟨0,-1⟩ 3)))
private theorem c_41 : checkTwoVarTree true (16384) (942080) (16384) (8192) (-557056) (753664) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨142,18⟩ ⟨3,-8⟩ 3) (.leaf ⟨1,3⟩ ⟨118,0⟩ ⟨1,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨92,10⟩ ⟨0,-3⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨88,11⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨118,-2⟩ ⟨-1,-5⟩ 4))))
private theorem c_43 : checkTwoVarTree true (49152) (925696) (16384) (8192) (-557056) (753664) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨0,-7⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨130,16⟩ ⟨4,-9⟩ 3) (.leaf ⟨0,4⟩ ⟨138,8⟩ ⟨3,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨192,28⟩ ⟨0,-7⟩ 3)))
private theorem c_44 : checkTwoVarTree true (49152) (942080) (16384) (8192) (-557056) (753664) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨71,-7⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,32⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨204,58⟩ ⟨0,-3⟩ 2))) (.leaf ⟨0,0⟩ ⟨102,21⟩ ⟨0,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨196,-24⟩ ⟨-1,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨0,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨208,14⟩ ⟨0,-5⟩ 2))) (.leaf ⟨0,0⟩ ⟨200,2⟩ ⟨-1,-4⟩ 3)))
private theorem c_47 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-557056) (753664) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨102,16⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨132,32⟩ ⟨1,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨4,-15⟩ 3) (.leaf ⟨0,1⟩ ⟨128,44⟩ ⟨3,-7⟩ 7)) (.splitX2 (.leaf ⟨0,1⟩ ⟨44,-2⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨96,16⟩ ⟨1,-5⟩ 3))))
private theorem c_49 : checkTwoVarTree true (81920) (925696) (16384) (8192) (-557056) (753664) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨108,32⟩ ⟨1,-4⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨180,32⟩ ⟨2,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨176,24⟩ ⟨2,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,40⟩ ⟨1,-5⟩ 4)))
private theorem c_50 : checkTwoVarTree true (81920) (942080) (16384) (8192) (-557056) (753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨204,0⟩ ⟨1,-8⟩ 7) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨0,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨190,50⟩ ⟨5,-9⟩ 3) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨192,72⟩ ⟨5,-10⟩ 3))) (.leaf ⟨0,1⟩ ⟨212,18⟩ ⟨1,-10⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨0,4⟩ ⟨126,32⟩ ⟨5,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-5⟩ 4))))
private theorem c_52 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-6⟩ ⟨0,-5⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨1,-6⟩ 2))) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨0,-5⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨33,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨202,0⟩ ⟨0,-5⟩ 4)))
private theorem c_54 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-557056) (753664) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_48 t_55
private theorem c_56 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-557056) (753664) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := .splitX3 t_39 t_56
private theorem c_57 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (753664) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_39 c_56
private def t_58 : TwoVarTree := .splitY3 t_20 t_57
private theorem c_58 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_20 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-26⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-84⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-2,3⟩ ⟨204,-44⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨192,-48⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-589824) (688128) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨122,-8⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨218,-4⟩ ⟨1,-6⟩ 6) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨38,-2⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨0,-3⟩ 6))
private theorem c_60 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-622592) (753664) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨74,-15⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨216,-44⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨74,-11⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-30⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨70,-20⟩ ⟨0,-3⟩ 5)))
private theorem c_61 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-622592) (753664) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-622592) (753664) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,82⟩ ⟨3,-4⟩ 3))
private theorem c_63 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-557056) (753664) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-589824) (753664) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_59 t_64
private theorem c_65 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 3) (.leaf ⟨-2,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-88⟩ ⟨-1,-2⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_66 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-82⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨192,-84⟩ ⟨0,0⟩ 4))
private theorem c_68 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-589824) (688128) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨204,-4⟩ ⟨1,-4⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨158,4⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨176,-8⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,1⟩ ⟨186,8⟩ ⟨1,-4⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨104,32⟩ ⟨2,-3⟩ 7) (.leaf ⟨0,1⟩ ⟨208,-40⟩ ⟨0,-4⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨150,18⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-84⟩ ⟨-1,-1⟩ 3)))
private theorem c_69 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-589824) (753664) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-80⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,18⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨88,-33⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 4)))
private theorem c_71 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-589824) (720896) (65536) (65536) t_73 = true := combine_splitX2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitY2 t_58 t_73
private theorem c_74 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-589824) (720896) (65536) (65536) t_74 = true := combine_splitY2 (by decide) c_58 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨104,16⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,7⟩ ⟨214,32⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,8⟩ ⟨218,-2⟩ ⟨3,-6⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨130,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,7⟩ ⟨218,-8⟩ ⟨3,-7⟩ 4)))
private theorem c_75 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,12⟩ ⟨1,-4⟩ 4) (.splitX3 (.leaf ⟨-1,5⟩ ⟨218,36⟩ ⟨2,-5⟩ 6) (.leaf ⟨0,1⟩ ⟨202,-20⟩ ⟨1,-4⟩ 4))) (.leaf ⟨0,12⟩ ⟨180,-16⟩ ⟨1,-2⟩ 7))
private theorem c_76 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-622592) (688128) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-622592) (688128) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-68⟩ ⟨-1,-3⟩ 8) (.leaf ⟨0,0⟩ ⟨212,-32⟩ ⟨0,-3⟩ 4))
private theorem c_78 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-557056) (688128) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨4,-7⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨-2,5⟩ ⟨174,70⟩ ⟨4,-5⟩ 5) (.leaf ⟨1,6⟩ ⟨200,-24⟩ ⟨1,-5⟩ 3)) (.leaf ⟨1,3⟩ ⟨218,2⟩ ⟨3,-8⟩ 2)))
private theorem c_80 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-622592) (737280) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨212,-90⟩ ⟨1,-7⟩ 2)) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,7⟩ ⟨188,28⟩ ⟨4,-5⟩ 2) (.leaf ⟨1,5⟩ ⟨152,-20⟩ ⟨2,-5⟩ 2)) (.leaf ⟨1,7⟩ ⟨214,-22⟩ ⟨1,-4⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨218,10⟩ ⟨3,-6⟩ 4) (.leaf ⟨0,3⟩ ⟨218,30⟩ ⟨3,-5⟩ 3)) (.leaf ⟨0,4⟩ ⟨150,-16⟩ ⟨1,-3⟩ 3)))
private theorem c_81 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-622592) (737280) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-622592) (737280) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨3,4⟩ ⟨212,-90⟩ ⟨-1,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨2,-5⟩ 2))) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨148,12⟩ ⟨3,-5⟩ 4))))
private theorem c_83 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-622592) (770048) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨154,4⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨-1,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,5⟩ ⟨154,-16⟩ ⟨2,-6⟩ 3) (.leaf ⟨1,3⟩ ⟨218,6⟩ ⟨3,-10⟩ 2)) (.leaf ⟨1,3⟩ ⟨164,4⟩ ⟨2,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-52⟩ ⟨-1,-3⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨104,16⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-46⟩ ⟨-1,-5⟩ 3))))
private theorem c_85 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨186,-36⟩ ⟨1,-6⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨216,12⟩ ⟨3,-8⟩ 2) (.leaf ⟨1,2⟩ ⟨148,-20⟩ ⟨1,-5⟩ 2)) (.leaf ⟨1,2⟩ ⟨208,-16⟩ ⟨1,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨172,-16⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,8⟩ ⟨156,0⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-3⟩ 3))))
private theorem c_86 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitY3 t_79 t_88
private theorem c_89 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_79 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨204,-8⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-56⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨1,3⟩ ⟨136,-90⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 2)))
private theorem c_90 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨218,0⟩ ⟨3,-8⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨214,-16⟩ ⟨3,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨210,-20⟩ ⟨0,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨210,60⟩ ⟨4,-7⟩ 8))) (.splitY3 (.leaf ⟨0,1⟩ ⟨212,12⟩ ⟨2,-5⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨0,-6⟩ 4) (.leaf ⟨0,1⟩ ⟨200,16⟩ ⟨2,-5⟩ 3))))
private theorem c_91 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨186,18⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨212,-42⟩ ⟨1,-5⟩ 3)) (.splitX3 (.leaf ⟨1,3⟩ ⟨218,-24⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-4⟩ ⟨1,-5⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨216,-40⟩ ⟨1,-5⟩ 4) (.leaf ⟨1,3⟩ ⟨208,-56⟩ ⟨0,-4⟩ 4)))
private theorem c_92 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-622592) (753664) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨166,-32⟩ ⟨-1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨-1,-4⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨57,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-26⟩ ⟨0,-3⟩ 3)))
private theorem c_94 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-589824) (753664) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY3 t_90 t_95
private theorem c_96 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitY2 t_89 t_96
private theorem c_97 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_89 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨170,-6⟩ ⟨2,-3⟩ 2) (.leaf ⟨1,2⟩ ⟨218,-8⟩ ⟨1,-5⟩ 3)) (.leaf ⟨1,6⟩ ⟨202,0⟩ ⟨2,-3⟩ 3)) (.splitY2 (.leaf ⟨0,6⟩ ⟨214,6⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,2⟩ ⟨218,24⟩ ⟨1,-3⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-40⟩ ⟨0,-1⟩ 3)))
private theorem c_98 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨-1,5⟩ ⟨218,20⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨130,48⟩ ⟨1,-3⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,5⟩ ⟨176,0⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,6⟩ ⟨218,-8⟩ ⟨3,-6⟩ 2))) (.splitX3 (.leaf ⟨0,5⟩ ⟨150,-8⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,6⟩ ⟨214,2⟩ ⟨3,-4⟩ 2))) (.splitY2 (.leaf ⟨-1,4⟩ ⟨218,56⟩ ⟨2,-4⟩ 6) (.leaf ⟨1,6⟩ ⟨218,-8⟩ ⟨3,-5⟩ 3)))
private theorem c_99 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-622592) (737280) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨160,-74⟩ ⟨-1,-7⟩ 2))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨216,-26⟩ ⟨1,-4⟩ 2) (.leaf ⟨0,3⟩ ⟨218,-10⟩ ⟨1,-5⟩ 2))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,5⟩ ⟨208,-48⟩ ⟨1,-5⟩ 4) .skip) (.leaf ⟨2,1⟩ ⟨218,16⟩ ⟨4,-7⟩ 3)) (.splitY2 (.leaf ⟨-1,6⟩ ⟨218,52⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,6⟩ ⟨109,-14⟩ ⟨2,-3⟩ 3))))
private theorem c_100 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-622592) (770048) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨72,-2⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨214,12⟩ ⟨4,-7⟩ 2) (.leaf ⟨0,5⟩ ⟨218,2⟩ ⟨3,-7⟩ 2)) (.leaf ⟨0,4⟩ ⟨162,4⟩ ⟨2,-5⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨70,4⟩ ⟨1,-2⟩ 4)))
private theorem c_102 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨94,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨148,-24⟩ ⟨1,-4⟩ 6)) (.leaf ⟨1,2⟩ ⟨188,-16⟩ ⟨1,-4⟩ 3))
private theorem c_103 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-557056) (753664) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := .splitY3 t_98 t_105
private theorem c_106 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_98 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨33,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,-56⟩ ⟨0,-1⟩ 4)) (.leaf ⟨-1,0⟩ ⟨204,68⟩ ⟨0,0⟩ 4))
private theorem c_107 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-589824) (688128) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,-14⟩ ⟨1,-4⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨154,-22⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,2⟩ ⟨216,-2⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,12⟩ ⟨148,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨216,-18⟩ ⟨1,-4⟩ 4))
private theorem c_108 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,16⟩ ⟨2,-3⟩ 2) (.splitX3 (.leaf ⟨0,4⟩ ⟨218,-48⟩ ⟨0,-3⟩ 7) (.leaf ⟨-1,4⟩ ⟨218,-22⟩ ⟨1,-3⟩ 3))) (.leaf ⟨-2,4⟩ ⟨138,30⟩ ⟨1,-2⟩ 3))
private theorem c_109 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-622592) (753664) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-622592) (753664) (32768) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,-20⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-52⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-3⟩ 5))
private theorem c_111 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-557056) (753664) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-589824) (753664) (65536) (32768) t_112 = true := combine_splitX3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitY3 t_107 t_112
private theorem c_113 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_113 = true := combine_splitY3 (by decide) c_107 c_112
private def t_114 : TwoVarTree := .splitY2 t_106 t_113
private theorem c_114 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_114 = true := combine_splitY2 (by decide) c_106 c_113
private def t_115 : TwoVarTree := .splitX2 t_97 t_114
private theorem c_115 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_115 = true := combine_splitX2 (by decide) c_97 c_114
private def t_116 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-84⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 3))
private theorem c_116 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-589824) (688128) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨200,24⟩ ⟨2,-5⟩ 6) (.leaf ⟨0,1⟩ ⟨200,-50⟩ ⟨0,-3⟩ 4)) (.splitY2 (.leaf ⟨-1,5⟩ ⟨216,24⟩ ⟨3,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨168,16⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-84⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨214,-84⟩ ⟨0,0⟩ 3)))
private theorem c_117 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-589824) (753664) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY3 t_116 t_117
private theorem c_118 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨92,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-3⟩ 3)) (.leaf ⟨-1,1⟩ ⟨214,-68⟩ ⟨0,0⟩ 4)))
private theorem c_119 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨184,-8⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_121 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-589824) (720896) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY3 (.leaf ⟨-1,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3)))
private theorem c_122 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-589824) (720896) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX2 t_120 t_123
private theorem c_124 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-589824) (720896) (65536) (65536) t_124 = true := combine_splitX2 (by decide) c_120 c_123
private def t_125 : TwoVarTree := .splitY2 t_115 t_124
private theorem c_125 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-589824) (720896) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_115 c_124
private def t_126 : TwoVarTree := .splitX2 t_74 t_125
private theorem c_126 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-589824) (720896) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_74 c_125

def s3_tree_248 : TwoVarTree := t_126
theorem s3_cert_248 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-589824) (720896) (65536) (65536) s3_tree_248 = true := c_126

end DualSmale
