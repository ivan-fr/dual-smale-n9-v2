import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (851968) (327680) (65536) (65536) (131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 5) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) .skip) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-3⟩ 3) (.splitX2 (.leaf ⟨64,0⟩ ⟨55,-33⟩ ⟨0,0⟩ 5) (.leaf ⟨112,0⟩ ⟨153,-77⟩ ⟨0,0⟩ 2))))))
private theorem c_1 : checkTwoVarTree true (851968) (327680) (65536) (65536) (65536) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨28,11⟩ ⟨144,-16⟩ ⟨0,0⟩ 1))))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨13,5⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨28,11⟩ ⟨138,-12⟩ ⟨0,0⟩ 1))) (.leaf ⟨13,6⟩ ⟨104,0⟩ ⟨0,0⟩ 4)))) .skip)))
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (32768) (1015808) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨28,11⟩ ⟨148,-8⟩ ⟨0,0⟩ 2)) .skip))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨28,11⟩ ⟨132,-16⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.leaf ⟨28,11⟩ ⟨146,-16⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨13,6⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨7,3⟩ ⟨35,-4⟩ ⟨0,0⟩ 1)))))) .skip)))
private theorem c_3 : checkTwoVarTree true (851968) (327680) (65536) (65536) (98304) (1015808) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (851968) (327680) (65536) (65536) (65536) (1015808) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (851968) (327680) (65536) (65536) (65536) (983040) (65536) (65536) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-3⟩ 5))
private theorem c_6 : checkTwoVarTree true (851968) (294912) (65536) (32768) (163840) (950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨25,0⟩ ⟨0,0⟩ ⟨0,-2⟩ 3) .skip)
private theorem c_7 : checkTwoVarTree true (819200) (360448) (32768) (32768) (163840) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨47,0⟩ ⟨0,0⟩ ⟨0,-4⟩ 3)))
private theorem c_8 : checkTwoVarTree true (884736) (344064) (32768) (16384) (163840) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨60,8⟩ ⟨8,-3⟩ ⟨0,-7⟩ 3) .skip)) (.splitY3 (.leaf ⟨126,0⟩ ⟨110,-65⟩ ⟨0,-6⟩ 1) (.splitX3 (.leaf ⟨110,4⟩ ⟨182,-97⟩ ⟨0,-15⟩ 2) (.leaf ⟨96,0⟩ ⟨138,-81⟩ ⟨1,-15⟩ 4)))) (.leaf ⟨67,34⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (884736) (376832) (32768) (16384) (163840) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (884736) (360448) (32768) (32768) (163840) (950272) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (851968) (360448) (65536) (32768) (163840) (950272) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (851968) (327680) (65536) (65536) (163840) (950272) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨25,-2⟩ ⟨0,0⟩ ⟨0,-2⟩ 3) .skip)))
private theorem c_13 : checkTwoVarTree true (851968) (294912) (65536) (32768) (229376) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨67,-4⟩ ⟨0,0⟩ ⟨0,-8⟩ 3) .skip) .skip)
private theorem c_14 : checkTwoVarTree true (819200) (360448) (32768) (32768) (229376) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨25,-2⟩ ⟨0,0⟩ ⟨0,-2⟩ 2) .skip) (.splitY3 (.leaf ⟨13,-1⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨116,-55⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨118,0⟩ ⟨171,-80⟩ ⟨2,-15⟩ 2) (.leaf ⟨96,-2⟩ ⟨147,-72⟩ ⟨2,-15⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (884736) (344064) (32768) (16384) (229376) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨62,6⟩ ⟨8,-3⟩ ⟨1,-7⟩ 3) .skip) (.splitY3 (.leaf ⟨112,0⟩ ⟨119,-64⟩ ⟨2,-15⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨120,-2⟩ ⟨83,-42⟩ ⟨0,0⟩ 1) (.leaf ⟨96,2⟩ ⟨162,-77⟩ ⟨3,-15⟩ 5)) (.leaf ⟨50,25⟩ ⟨116,0⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (884736) (376832) (32768) (16384) (229376) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (884736) (360448) (32768) (32768) (229376) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (851968) (360448) (65536) (32768) (229376) (950272) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (851968) (327680) (65536) (65536) (229376) (950272) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitX3 t_12 t_19
private theorem c_20 : checkTwoVarTree true (851968) (327680) (65536) (65536) (196608) (950272) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨13,5⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨78,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨84,0⟩ ⟨0,0⟩ 2)))))) .skip))) .skip)
private theorem c_21 : checkTwoVarTree true (851968) (327680) (65536) (65536) (196608) (1015808) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (851968) (327680) (65536) (65536) (196608) (983040) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_5 t_22
private theorem c_23 : checkTwoVarTree true (851968) (327680) (65536) (65536) (131072) (983040) (131072) (65536) t_23 = true := combine_splitX3 (by decide) c_5 c_22
private def t_24 : TwoVarTree := .splitY3 t_0 t_23
private theorem c_24 : checkTwoVarTree true (851968) (327680) (65536) (65536) (131072) (917504) (131072) (131072) t_24 = true := combine_splitY3 (by decide) c_0 c_23
private def t_25 : TwoVarTree := (.leaf ⟨176,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 4)
private theorem c_25 : checkTwoVarTree true (983040) (327680) (65536) (65536) (131072) (851968) (131072) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1) .skip) (.leaf ⟨53,15⟩ ⟨160,-6⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨176,0⟩ ⟨8,-3⟩ ⟨0,-8⟩ 2) .skip) (.leaf ⟨80,0⟩ ⟨177,-57⟩ ⟨0,0⟩ 4))))
private theorem c_26 : checkTwoVarTree true (950272) (278528) (32768) (16384) (65536) (983040) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨118,-49⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨80,0⟩ ⟨173,-71⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨29,9⟩ ⟨104,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨51,17⟩ ⟨134,-4⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨32,0⟩ ⟨75,-31⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨45,9⟩ ⟨124,-16⟩ ⟨0,0⟩ 4))))
private theorem c_27 : checkTwoVarTree true (950272) (311296) (32768) (16384) (65536) (983040) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (950272) (294912) (32768) (32768) (65536) (983040) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨122,-39⟩ ⟨0,0⟩ 5))
private theorem c_29 : checkTwoVarTree true (1015808) (294912) (32768) (32768) (65536) (983040) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (983040) (294912) (65536) (32768) (65536) (983040) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨31,0⟩ ⟨0,0⟩ ⟨0,-2⟩ 4) .skip) (.leaf ⟨32,0⟩ ⟨59,-19⟩ ⟨0,0⟩ 7)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨96,4⟩ ⟨151,-41⟩ ⟨0,0⟩ 4)))))
private theorem c_31 : checkTwoVarTree true (950272) (278528) (32768) (16384) (196608) (983040) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨34,0⟩ ⟨13,-5⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨119,-48⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨35,18⟩ ⟨124,14⟩ ⟨0,0⟩ 6) .skip)) (.leaf ⟨59,19⟩ ⟨136,-2⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨116,-4⟩ ⟨199,-83⟩ ⟨2,-15⟩ 2)) .skip) .skip)) (.leaf ⟨53,17⟩ ⟨128,0⟩ ⟨0,0⟩ 7))))
private theorem c_32 : checkTwoVarTree true (950272) (311296) (32768) (16384) (196608) (983040) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (950272) (294912) (32768) (32768) (196608) (983040) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨11,4⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨61,-19⟩ ⟨0,0⟩ 5)))
private theorem c_34 : checkTwoVarTree true (1015808) (294912) (32768) (32768) (196608) (983040) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (983040) (294912) (65536) (32768) (196608) (983040) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (983040) (294912) (65536) (32768) (131072) (983040) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.leaf ⟨74,-4⟩ ⟨25,-11⟩ ⟨0,0⟩ 2)
private theorem c_37 : checkTwoVarTree true (950272) (344064) (32768) (16384) (65536) (950272) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨78,-2⟩ ⟨173,-85⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨45,31⟩ ⟨144,32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨184,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨152,-12⟩ ⟨0,0⟩ 2))))) (.leaf ⟨29,10⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨72,-8⟩ ⟨173,-92⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨44,11⟩ ⟨124,-16⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨29,10⟩ ⟨88,0⟩ ⟨0,0⟩ 3)))
private theorem c_38 : checkTwoVarTree true (950272) (344064) (32768) (16384) (65536) (1015808) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (950272) (344064) (32768) (16384) (65536) (983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.leaf ⟨151,63⟩ ⟨112,0⟩ ⟨0,0⟩ 2)
private theorem c_40 : checkTwoVarTree true (950272) (376832) (32768) (16384) (65536) (950272) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,11⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨160,-16⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨152,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨7,3⟩ ⟨22,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,3⟩ ⟨104,-6⟩ ⟨0,0⟩ 7))) (.leaf ⟨29,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2))
private theorem c_41 : checkTwoVarTree true (950272) (376832) (32768) (16384) (32768) (1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨44,11⟩ ⟨126,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨14,6⟩ ⟨43,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,3⟩ ⟨84,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,3⟩ ⟨72,0⟩ ⟨0,0⟩ 7)))) (.leaf ⟨29,11⟩ ⟨96,0⟩ ⟨0,0⟩ 2))
private theorem c_42 : checkTwoVarTree true (950272) (376832) (32768) (16384) (98304) (1015808) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (950272) (376832) (32768) (16384) (65536) (1015808) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (950272) (376832) (32768) (16384) (65536) (983040) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (950272) (360448) (32768) (32768) (65536) (983040) (65536) (65536) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 3))
private theorem c_46 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (65536) (983040) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (983040) (360448) (65536) (32768) (65536) (983040) (65536) (65536) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.leaf ⟨8,3⟩ ⟨4,0⟩ ⟨0,0⟩ 2) (.leaf ⟨79,30⟩ ⟨56,0⟩ ⟨0,0⟩ 5))
private theorem c_48 : checkTwoVarTree true (950272) (344064) (32768) (16384) (196608) (950272) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨80,0⟩ ⟨182,-83⟩ ⟨0,-8⟩ 4) .skip) (.splitY3 (.leaf ⟨28,11⟩ ⟨90,0⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨53,19⟩ ⟨132,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨41,24⟩ ⟨120,20⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨29,10⟩ ⟨94,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨28,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨29,11⟩ ⟨98,0⟩ ⟨0,0⟩ 2))) .skip)) (.leaf ⟨53,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_49 : checkTwoVarTree true (950272) (344064) (32768) (16384) (196608) (1015808) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (950272) (344064) (32768) (16384) (196608) (983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨27,11⟩ ⟨22,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 6))
private theorem c_51 : checkTwoVarTree true (950272) (376832) (32768) (16384) (196608) (950272) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,11⟩ ⟨96,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨7,3⟩ ⟨25,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,3⟩ ⟨46,0⟩ ⟨0,0⟩ 2)) .skip))) (.leaf ⟨29,11⟩ ⟨84,0⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree true (950272) (376832) (32768) (16384) (163840) (1015808) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨28,11⟩ ⟨102,-4⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨29,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨14,6⟩ ⟨53,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨32,0⟩ ⟨0,0⟩ 7)) .skip)) (.leaf ⟨29,11⟩ ⟨72,0⟩ ⟨0,0⟩ 4))
private theorem c_53 : checkTwoVarTree true (950272) (376832) (32768) (16384) (229376) (1015808) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (950272) (376832) (32768) (16384) (196608) (1015808) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree true (950272) (376832) (32768) (16384) (196608) (983040) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (950272) (360448) (32768) (32768) (196608) (983040) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,5⟩ ⟨176,8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 2) (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 2) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 4)))
private theorem c_57 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (196608) (983040) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (983040) (360448) (65536) (32768) (196608) (983040) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_47 t_58
private theorem c_59 : checkTwoVarTree true (983040) (360448) (65536) (32768) (131072) (983040) (131072) (65536) t_59 = true := combine_splitX3 (by decide) c_47 c_58
private def t_60 : TwoVarTree := .splitY2 t_36 t_59
private theorem c_60 : checkTwoVarTree true (983040) (327680) (65536) (65536) (131072) (983040) (131072) (65536) t_60 = true := combine_splitY2 (by decide) c_36 c_59
private def t_61 : TwoVarTree := .splitY3 t_25 t_60
private theorem c_61 : checkTwoVarTree true (983040) (327680) (65536) (65536) (131072) (917504) (131072) (131072) t_61 = true := combine_splitY3 (by decide) c_25 c_60
private def t_62 : TwoVarTree := .splitX2 t_24 t_61
private theorem c_62 : checkTwoVarTree true (917504) (327680) (131072) (65536) (131072) (917504) (131072) (131072) t_62 = true := combine_splitX2 (by decide) c_24 c_61

def s3_tree_173 : TwoVarTree := t_62
theorem s3_cert_173 : checkTwoVarTree true (917504) (327680) (131072) (65536) (131072) (917504) (131072) (131072) s3_tree_173 = true := c_62

end DualSmale
