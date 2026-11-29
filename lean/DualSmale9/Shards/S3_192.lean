import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨28,0⟩ ⟨-3,-32⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨1,117⟩ ⟨140,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨112,10⟩ ⟨9,-144⟩ ⟨0,0⟩ 3)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨29,3⟩ ⟨1,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨12,52⟩ ⟨156,-12⟩ ⟨0,1⟩ 2))))) (.splitY2 .skip (.splitX2 (.leaf ⟨-21,112⟩ ⟨144,8⟩ ⟨0,0⟩ 5) (.leaf ⟨3,43⟩ ⟨56,-8⟩ ⟨0,0⟩ 3)))))))))
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-1015808) (32768) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨146,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_1 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-950272) (32768) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨134,72⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨148,72⟩ ⟨3,-7⟩ ⟨-1,0⟩ 4))
private theorem c_2 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-950272) (32768) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-3,-23⟩ ⟨0,0⟩ 4)
private theorem c_3 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-950272) (32768) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨21,-54⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5) (.leaf ⟨47,119⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨17,60⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨0,2⟩ ⟨90,0⟩ ⟨1,0⟩ 6) (.leaf ⟨47,119⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨152,4⟩ ⟨1,0⟩ 6)))
private theorem c_4 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-950272) (32768) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-950272) (32768) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨7,144⟩ ⟨128,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨-7,136⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_6 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-950272) (32768) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-950272) (32768) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (32768) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨140,72⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitY2 (.leaf ⟨32,0⟩ ⟨1,-19⟩ ⟨0,0⟩ 3) (.leaf ⟨5,133⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨104,8⟩ ⟨1,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 3)))
private theorem c_9 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (32768) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-950272) (32768) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-950272) (32768) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .splitX3 t_0 t_11
private theorem c_12 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (32768) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,60⟩ ⟨158,-14⟩ ⟨0,1⟩ 2)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-25,108⟩ ⟨152,12⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨5,84⟩ ⟨112,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,24⟩ ⟨132,-6⟩ ⟨1,0⟩ 3))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨4,53⟩ ⟨156,0⟩ ⟨0,1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨3,84⟩ ⟨120,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨124,-42⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,12⟩ ⟨116,0⟩ ⟨1,0⟩ 4))))))))))
private theorem c_13 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-1015808) (98304) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨150,26⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_14 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-950272) (98304) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨144,-32⟩ ⟨0,-8⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨144,36⟩ ⟨0,-30⟩ ⟨-1,0⟩ 2)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-2,-43⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨29,0⟩ ⟨-1,-21⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨32,0⟩ ⟨-1,-19⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨20,0⟩ ⟨-1,-18⟩ ⟨0,0⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-950272) (98304) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨160,0⟩ ⟨0,-32⟩ ⟨0,1⟩ 4) (.splitX3 .skip (.leaf ⟨46,119⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,0⟩ 6)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,5⟩ ⟨124,-2⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,9⟩ ⟨128,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,4⟩ ⟨152,20⟩ ⟨1,0⟩ 5))))
private theorem c_16 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-950272) (98304) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,61⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨126,2⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,124⟩ ⟨128,4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨60,2⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨59,0⟩ ⟨-4,-64⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_17 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-950272) (98304) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-950272) (98304) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (98304) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,-19⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨104,0⟩ ⟨0,-83⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-114⟩ ⟨0,0⟩ 5) (.leaf ⟨136,0⟩ ⟨-1,-126⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨66,4⟩ ⟨3,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨126,2⟩ ⟨-1,-124⟩ ⟨0,0⟩ 2))))
private theorem c_20 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-950272) (98304) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨5,81⟩ ⟨168,2⟩ ⟨0,1⟩ 3)) (.leaf ⟨8,143⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨132,-4⟩ ⟨7,-125⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨9,125⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,18⟩ ⟨20,0⟩ ⟨0,0⟩ 2))))
private theorem c_21 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-950272) (98304) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-950272) (98304) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 5) (.leaf ⟨48,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨-6,95⟩ ⟨140,4⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-950272) (98304) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (98304) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-950272) (98304) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY2 t_14 t_25
private theorem c_26 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-950272) (98304) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_14 c_25
private def t_27 : TwoVarTree := .splitX3 t_13 t_26
private theorem c_27 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (98304) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_13 c_26
private def t_28 : TwoVarTree := .splitY3 t_12 t_27
private theorem c_28 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (65536) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_12 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨42,-8⟩ ⟨-7,-42⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨22,127⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-14,-127⟩ ⟨0,0⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-21,-126⟩ ⟨0,0⟩ 8))) (.splitY2 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨112,-18⟩ ⟨-16,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨0,33⟩ ⟨40,0⟩ ⟨0,0⟩ 3))))))))
private theorem c_29 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-1015808) (32768) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,11⟩ ⟨214,36⟩ ⟨1,1⟩ 4) (.leaf ⟨1,7⟩ ⟨216,56⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨202,48⟩ ⟨1,1⟩ 6) (.leaf ⟨1,9⟩ ⟨216,64⟩ ⟨1,1⟩ 4)))))))
private theorem c_30 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1032192) (16384) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-1,29⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,108⟩ ⟨128,2⟩ ⟨0,0⟩ 4))))
private theorem c_31 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-999424) (16384) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨11,109⟩ ⟨128,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨-8,65⟩ ⟨80,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨114,18⟩ ⟨25,-160⟩ ⟨0,0⟩ 3) (.leaf ⟨96,10⟩ ⟨10,-143⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨108,20⟩ ⟨19,-143⟩ ⟨0,0⟩ 3) (.leaf ⟨1,45⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,79⟩ ⟨130,0⟩ ⟨0,0⟩ 4)))
private theorem c_32 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-999424) (16384) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-999424) (16384) (16384) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (16384) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-1,5⟩ ⟨212,48⟩ ⟨1,1⟩ 4) (.leaf ⟨-1,30⟩ ⟨52,0⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨8,43⟩ ⟨210,18⟩ ⟨0,1⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨88,-12⟩ ⟨1,0⟩ 4)) (.leaf ⟨-3,38⟩ ⟨200,60⟩ ⟨0,1⟩ 2)))))))
private theorem c_35 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1032192) (49152) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-4,121⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-11,116⟩ ⟨144,12⟩ ⟨0,0⟩ 4))))
private theorem c_36 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-999424) (49152) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨11,53⟩ ⟨180,6⟩ ⟨0,1⟩ 2)) (.leaf ⟨-8,61⟩ ⟨80,6⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-7,45⟩ ⟨66,8⟩ ⟨0,0⟩ 3) (.leaf ⟨11,53⟩ ⟨216,10⟩ ⟨0,1⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨-19,102⟩ ⟨144,8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,45⟩ ⟨66,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,79⟩ ⟨136,-4⟩ ⟨0,0⟩ 4)))
private theorem c_37 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-999424) (49152) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-999424) (49152) (16384) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (49152) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY3 t_34 t_39
private theorem c_40 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (32768) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_34 c_39
private def t_41 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨96,-42⟩ ⟨-67,-141⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-4⟩ ⟨-9,-154⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨88,-24⟩ ⟨-35,-137⟩ ⟨0,0⟩ 5) (.leaf ⟨96,-24⟩ ⟨-41,-158⟩ ⟨0,0⟩ 3))))))
private theorem c_41 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1032192) (16384) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨2,129⟩ ⟨144,2⟩ ⟨0,0⟩ 6) (.leaf ⟨1,106⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨112,-22⟩ ⟨-29,-141⟩ ⟨0,0⟩ 3) (.leaf ⟨102,-32⟩ ⟨-45,-141⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-17,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨-11,81⟩ ⟨128,20⟩ ⟨0,0⟩ 3)))
private theorem c_42 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-999424) (16384) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (16384) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨94,-26⟩ ⟨-44,-153⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-8,65⟩ ⟨104,2⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,86⟩ ⟨138,-2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,79⟩ ⟨130,-2⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨-2,89⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨15,42⟩ ⟨212,28⟩ ⟨0,1⟩ 2))))))
private theorem c_44 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1032192) (49152) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-27,-125⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-22⟩ ⟨-27,-142⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨112,-10⟩ ⟨-17,-149⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-22⟩ ⟨-31,-141⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨116,-4⟩ ⟨-9,-157⟩ ⟨0,0⟩ 3) (.leaf ⟨15,90⟩ ⟨130,-22⟩ ⟨0,0⟩ 3)) (.leaf ⟨22,79⟩ ⟨142,-24⟩ ⟨0,0⟩ 5)))
private theorem c_45 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-999424) (49152) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (49152) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (32768) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨2,13⟩ ⟨208,36⟩ ⟨1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨1,13⟩ ⟨202,48⟩ ⟨1,1⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-5⟩ ⟨-14,-70⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨44,-10⟩ ⟨-15,-70⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨10,45⟩ ⟨218,38⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨6,41⟩ ⟨218,62⟩ ⟨0,1⟩ 2))))) (.leaf ⟨48,-8⟩ ⟨-7,-78⟩ ⟨0,0⟩ 4))
private theorem c_48 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-1015808) (16384) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨4,45⟩ ⟨72,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-12,45⟩ ⟨72,8⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,59⟩ ⟨218,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨11,47⟩ ⟨218,26⟩ ⟨0,1⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨10,41⟩ ⟨218,46⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨10,45⟩ ⟨218,30⟩ ⟨0,1⟩ 2))))) (.leaf ⟨11,60⟩ ⟨218,20⟩ ⟨0,1⟩ 2))
private theorem c_49 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-1015808) (49152) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-1015808) (32768) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,41⟩ ⟨214,40⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨9,40⟩ ⟨218,38⟩ ⟨0,1⟩ 2) (.leaf ⟨2,5⟩ ⟨216,54⟩ ⟨1,1⟩ 3))) (.leaf ⟨6,67⟩ ⟨124,-14⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,37⟩ ⟨206,56⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨9,44⟩ ⟨218,22⟩ ⟨0,1⟩ 2) (.leaf ⟨-8,63⟩ ⟨128,18⟩ ⟨0,0⟩ 3))) (.leaf ⟨-9,67⟩ ⟨134,24⟩ ⟨0,0⟩ 3)))
private theorem c_51 : checkTwoVarTree true (475136) (909312) (16384) (8192) (-1015808) (32768) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-1015808) (32768) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨15,43⟩ ⟨218,18⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨-3,76⟩ ⟨138,2⟩ ⟨0,0⟩ 5) (.leaf ⟨12,63⟩ ⟨128,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,66⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,40⟩ ⟨216,68⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨-3,61⟩ ⟨116,4⟩ ⟨0,0⟩ 5) (.leaf ⟨9,18⟩ ⟨140,-28⟩ ⟨1,0⟩ 4))) (.leaf ⟨-7,33⟩ ⟨64,16⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree true (507904) (892928) (16384) (8192) (-1015808) (32768) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨204,64⟩ ⟨1,1⟩ 4) (.leaf ⟨4,5⟩ ⟨144,-58⟩ ⟨1,0⟩ 3)) (.leaf ⟨9,58⟩ ⟨136,-2⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-32⟩ ⟨1,0⟩ 7) (.leaf ⟨5,20⟩ ⟨52,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨168,-20⟩ ⟨1,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (507904) (909312) (16384) (8192) (-1015808) (32768) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-1015808) (32768) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-1015808) (32768) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY2 t_47 t_56
private theorem c_57 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-1015808) (32768) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_47 c_56
private def t_58 : TwoVarTree := .splitX2 t_40 t_57
private theorem c_58 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-1015808) (32768) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_40 c_57
private def t_59 : TwoVarTree := .splitY2 t_29 t_58
private theorem c_59 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (32768) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_29 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-49⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨7,-49⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨9,-48⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨156,68⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨13,-76⟩ ⟨0,0⟩ 4)))
private theorem c_60 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-950272) (32768) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨112,2⟩ ⟨13,-68⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨34,0⟩ ⟨5,-21⟩ ⟨0,0⟩ 2))) (.leaf ⟨124,4⟩ ⟨21,-86⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨11,-37⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨7,74⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨124,12⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,127⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_61 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (32768) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (32768) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,14⟩ ⟨12,-115⟩ ⟨0,0⟩ 4) (.leaf ⟨-7,118⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨7,45⟩ ⟨64,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,84⟩ ⟨140,14⟩ ⟨0,0⟩ 4)))
private theorem c_63 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (32768) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨108,-4⟩ ⟨18,-141⟩ ⟨0,0⟩ 6) (.leaf ⟨25,1⟩ ⟨8,-39⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,71⟩ ⟨136,2⟩ ⟨0,0⟩ 3) (.leaf ⟨11,60⟩ ⟨144,2⟩ ⟨0,0⟩ 2)))
private theorem c_64 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (32768) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (32768) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (32768) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitX3 t_59 t_66
private theorem c_67 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (32768) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,121⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,66⟩ ⟨210,38⟩ ⟨0,1⟩ 3)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨112,-4⟩ ⟨-17,-143⟩ ⟨0,0⟩ 6)) (.leaf ⟨9,61⟩ ⟨202,36⟩ ⟨0,1⟩ 3))))))))
private theorem c_68 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-1015808) (98304) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨8,43⟩ ⟨206,16⟩ ⟨0,1⟩ 2)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨104,-20⟩ ⟨1,0⟩ 4)) .skip) (.leaf ⟨-3,43⟩ ⟨212,42⟩ ⟨0,1⟩ 2))))))
private theorem c_69 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1032192) (81920) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-16,101⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨114,-14⟩ ⟨-30,-143⟩ ⟨0,0⟩ 6))))
private theorem c_70 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-999424) (81920) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨8,57⟩ ⟨172,0⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨7,56⟩ ⟨184,10⟩ ⟨0,1⟩ 2) (.leaf ⟨-9,85⟩ ⟨124,2⟩ ⟨0,0⟩ 3))) (.leaf ⟨9,60⟩ ⟨200,-10⟩ ⟨0,1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨-21,86⟩ ⟨128,12⟩ ⟨0,0⟩ 5) (.leaf ⟨5,45⟩ ⟨68,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-11,78⟩ ⟨136,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨138,-8⟩ ⟨1,0⟩ 4))))
private theorem c_71 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-999424) (81920) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-999424) (81920) (16384) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX3 t_69 t_72
private theorem c_73 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (81920) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,43⟩ ⟨212,40⟩ ⟨0,1⟩ 2))))))
private theorem c_74 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1032192) (114688) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-5,48⟩ ⟨62,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨9,64⟩ ⟨184,-2⟩ ⟨0,1⟩ 3) (.leaf ⟨1,60⟩ ⟨200,24⟩ ⟨0,1⟩ 2)))))
private theorem c_75 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-999424) (114688) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨6,65⟩ ⟨176,-4⟩ ⟨0,1⟩ 3) (.leaf ⟨0,49⟩ ⟨164,24⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨1,63⟩ ⟨184,4⟩ ⟨0,1⟩ 3) (.leaf ⟨7,84⟩ ⟨126,-24⟩ ⟨0,0⟩ 5))) (.leaf ⟨7,46⟩ ⟨186,16⟩ ⟨0,1⟩ 8))
private theorem c_76 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-999424) (114688) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-13,46⟩ ⟨68,8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,14⟩ ⟨142,-22⟩ ⟨1,0⟩ 4)) (.leaf ⟨3,45⟩ ⟨72,-8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-7,62⟩ ⟨114,2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-999424) (114688) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-999424) (114688) (16384) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-999424) (114688) (16384) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (114688) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := .splitY3 t_73 t_80
private theorem c_81 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (98304) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_73 c_80
private def t_82 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨-5,46⟩ ⟨80,12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-5,46⟩ ⟨80,8⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-15,75⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨17,45⟩ ⟨218,24⟩ ⟨0,1⟩ 2))) (.leaf ⟨-1,55⟩ ⟨218,34⟩ ⟨0,1⟩ 2)))))
private theorem c_82 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1032192) (81920) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨17,57⟩ ⟨188,8⟩ ⟨0,1⟩ 3)) (.leaf ⟨3,58⟩ ⟨200,44⟩ ⟨0,1⟩ 3)) (.splitX2 (.leaf ⟨44,-4⟩ ⟨-7,-62⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-4⟩ ⟨-18,-141⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨-2,47⟩ ⟨66,0⟩ ⟨0,0⟩ 4) (.leaf ⟨96,8⟩ ⟨13,-147⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-11,79⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨7,24⟩ ⟨152,-8⟩ ⟨1,0⟩ 6))))
private theorem c_83 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-999424) (81920) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (81920) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,42⟩ ⟨202,68⟩ ⟨0,1⟩ 3))))
private theorem c_85 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1032192) (114688) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,60⟩ ⟨192,36⟩ ⟨0,1⟩ 3)) (.leaf ⟨3,58⟩ ⟨200,40⟩ ⟨0,1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨7,42⟩ ⟨62,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨5,44⟩ ⟨64,-15⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,59⟩ ⟨218,8⟩ ⟨0,1⟩ 3)))
private theorem c_86 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-999424) (114688) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-7,103⟩ ⟨146,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-13,90⟩ ⟨142,18⟩ ⟨0,0⟩ 3)) (.leaf ⟨-11,76⟩ ⟨122,16⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,62⟩ ⟨112,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨1,64⟩ ⟨126,4⟩ ⟨0,0⟩ 3)))
private theorem c_87 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-999424) (114688) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-999424) (114688) (16384) (16384) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX3 t_85 t_88
private theorem c_89 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (114688) (32768) (16384) t_89 = true := combine_splitX3 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitY3 t_84 t_89
private theorem c_90 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (98304) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_84 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨8,51⟩ ⟨218,18⟩ ⟨0,1⟩ 4)) (.splitX3 .skip (.leaf ⟨8,43⟩ ⟨208,32⟩ ⟨0,1⟩ 4))) (.leaf ⟨9,54⟩ ⟨218,32⟩ ⟨0,1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨-5,40⟩ ⟨200,64⟩ ⟨0,1⟩ 3)) (.leaf ⟨9,60⟩ ⟨218,8⟩ ⟨0,1⟩ 3)))
private theorem c_91 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-1015808) (98304) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,44⟩ ⟨216,28⟩ ⟨0,1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨9,61⟩ ⟨124,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨9,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨2,12⟩ ⟨112,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨-9,67⟩ ⟨140,20⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,40⟩ ⟨212,32⟩ ⟨0,1⟩ 3) (.leaf ⟨8,63⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨1,0⟩ 6)))
private theorem c_92 : checkTwoVarTree true (475136) (909312) (16384) (8192) (-1015808) (98304) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,41⟩ ⟨216,52⟩ ⟨0,1⟩ 3) (.splitY3 (.leaf ⟨3,5⟩ ⟨120,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨1,0⟩ 3))) (.splitY2 (.leaf ⟨-1,31⟩ ⟨64,4⟩ ⟨0,0⟩ 6) (.leaf ⟨4,7⟩ ⟨126,-18⟩ ⟨1,0⟩ 4))) (.leaf ⟨11,33⟩ ⟨80,-4⟩ ⟨0,0⟩ 4))
private theorem c_94 : checkTwoVarTree true (507904) (892928) (16384) (8192) (-1015808) (81920) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,43⟩ ⟨214,30⟩ ⟨0,1⟩ 2) (.leaf ⟨6,20⟩ ⟨140,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨-3,64⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨11,56⟩ ⟨130,-6⟩ ⟨0,0⟩ 4))
private theorem c_95 : checkTwoVarTree true (507904) (892928) (16384) (8192) (-1015808) (114688) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (507904) (892928) (16384) (8192) (-1015808) (98304) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,39⟩ ⟨218,42⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨172,-10⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨8,39⟩ ⟨218,36⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,0⟩ 3)))
private theorem c_97 : checkTwoVarTree true (507904) (909312) (16384) (8192) (-1015808) (98304) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_93 t_98
private theorem c_99 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-1015808) (98304) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_93 c_98
private def t_100 : TwoVarTree := .splitY2 t_90 t_99
private theorem c_100 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-1015808) (98304) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_90 c_99
private def t_101 : TwoVarTree := .splitX2 t_81 t_100
private theorem c_101 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-1015808) (98304) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_81 c_100
private def t_102 : TwoVarTree := .splitY2 t_68 t_101
private theorem c_102 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (98304) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_68 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨148,42⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitX3 .skip (.leaf ⟨102,2⟩ ⟨8,-57⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨146,90⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.splitX3 .skip (.leaf ⟨96,2⟩ ⟨11,-56⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨138,90⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX3 .skip (.leaf ⟨68,0⟩ ⟨9,-47⟩ ⟨0,0⟩ 2)))))
private theorem c_103 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-950272) (98304) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨10,-77⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨114,6⟩ ⟨12,-83⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-75⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨9,-97⟩ ⟨0,0⟩ 2))))
private theorem c_104 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-950272) (98304) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨14,-75⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨30,109⟩ ⟨202,2⟩ ⟨0,1⟩ 3))) (.splitY3 (.leaf ⟨32,0⟩ ⟨5,-28⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨26,83⟩ ⟨166,-16⟩ ⟨0,1⟩ 3) (.leaf ⟨62,4⟩ ⟨12,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨124,4⟩ ⟨21,-126⟩ ⟨0,0⟩ 2))))
private theorem c_105 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-950272) (98304) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-950272) (98304) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_103 t_106
private theorem c_107 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-950272) (98304) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_103 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨108,-4⟩ ⟨14,-71⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨136,0⟩ ⟨23,-93⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨19,-75⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨19,-73⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨128,0⟩ ⟨23,-73⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,20⟩ ⟨42,-111⟩ ⟨0,0⟩ 4) (.leaf ⟨124,-14⟩ ⟨5,-120⟩ ⟨0,0⟩ 6))))
private theorem c_108 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-950272) (98304) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,8⟩ ⟨27,-112⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨27,-110⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,127⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_109 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-950272) (98304) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (98304) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (98304) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨13,-111⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,128⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 3)))
private theorem c_112 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (98304) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-19,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨18,67⟩ ⟨118,-20⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨9,55⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨11,44⟩ ⟨124,0⟩ ⟨0,0⟩ 3)))
private theorem c_113 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (98304) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (98304) (32768) (32768) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY2 t_111 t_114
private theorem c_115 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (98304) (32768) (32768) t_115 = true := combine_splitY2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := .splitX3 t_102 t_115
private theorem c_116 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (98304) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_102 c_115
private def t_117 : TwoVarTree := .splitY3 t_67 t_116
private theorem c_117 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (65536) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_67 c_116
private def t_118 : TwoVarTree := .splitX2 t_28 t_117
private theorem c_118 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (65536) (65536) (65536) t_118 = true := combine_splitX2 (by decide) c_28 c_117
private def t_119 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_119 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (65536) (65536) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-917504) (65536) (131072) (65536) t_120 = true := combine_splitX3 (by decide) c_118 c_119

def s3_tree_192 : TwoVarTree := t_120
theorem s3_cert_192 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-917504) (65536) (131072) (65536) s3_tree_192 = true := c_120

end DualSmale
