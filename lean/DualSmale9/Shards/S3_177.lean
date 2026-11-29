import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (851968) (327680) (65536) (65536) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (851968) (327680) (65536) (65536) (294912) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨4,-15⟩ 3) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨83,-45⟩ ⟨0,0⟩ 3) (.leaf ⟨54,-2⟩ ⟨15,-8⟩ ⟨2,-7⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (360448) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (851968) (327680) (65536) (65536) (327680) (884736) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (851968) (327680) (65536) (65536) (327680) (851968) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree true (851968) (327680) (65536) (65536) (458752) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨28,-9⟩ ⟨0,0⟩ ⟨0,-4⟩ 2) .skip)))
private theorem c_6 : checkTwoVarTree true (851968) (294912) (65536) (32768) (425984) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨35,-12⟩ ⟨0,0⟩ ⟨0,-8⟩ 3) .skip) .skip) (.splitY2 (.splitY3 (.leaf ⟨108,-4⟩ ⟨0,0⟩ ⟨5,-14⟩ 2) (.splitX3 (.leaf ⟨78,0⟩ ⟨0,0⟩ ⟨5,-13⟩ 4) (.splitX2 .skip (.leaf ⟨128,-2⟩ ⟨24,-10⟩ ⟨8,-27⟩ 3)))) (.splitX2 (.splitY3 (.leaf ⟨96,-2⟩ ⟨28,-15⟩ ⟨5,-13⟩ 2) (.splitX3 (.leaf ⟨162,-40⟩ ⟨84,-69⟩ ⟨5,-43⟩ 5) .skip)) (.splitY2 (.leaf ⟨81,40⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨67,33⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))))
private theorem c_7 : checkTwoVarTree true (851968) (360448) (65536) (32768) (425984) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (851968) (327680) (65536) (65536) (425984) (884736) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨6,-13⟩ 5) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨14,-27⟩ 3) (.leaf ⟨50,-4⟩ ⟨0,0⟩ ⟨5,-13⟩ 8)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨120,-12⟩ ⟨20,-13⟩ ⟨13,-33⟩ 4) .skip) .skip) (.splitY3 (.leaf ⟨118,49⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨144,-8⟩ ⟨89,-44⟩ ⟨13,-30⟩ 2))) .skip))))))
private theorem c_9 : checkTwoVarTree true (851968) (327680) (65536) (65536) (491520) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (851968) (327680) (65536) (65536) (458752) (884736) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (851968) (327680) (65536) (65536) (458752) (851968) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (851968) (327680) (65536) (65536) (393216) (851968) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨25,-4⟩ ⟨0,0⟩ ⟨0,-2⟩ 3) .skip))
private theorem c_13 : checkTwoVarTree true (851968) (294912) (65536) (32768) (294912) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (819200) (360448) (32768) (32768) (294912) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-14⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨128,8⟩ ⟨30,-11⟩ ⟨3,-14⟩ 2) .skip) (.splitY3 (.leaf ⟨119,55⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨96,0⟩ ⟨143,-63⟩ ⟨2,-15⟩ 2)) .skip))))
private theorem c_15 : checkTwoVarTree true (884736) (344064) (32768) (16384) (294912) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨108,0⟩ ⟨112,-61⟩ ⟨3,-15⟩ 2) .skip) (.splitX3 (.leaf ⟨114,4⟩ ⟨128,-63⟩ ⟨5,-19⟩ 2) (.leaf ⟨80,45⟩ ⟨122,0⟩ ⟨13,-13⟩ 2))) .skip) (.splitY2 (.splitY3 (.leaf ⟨144,0⟩ ⟨117,-56⟩ ⟨3,-15⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨96,0⟩ ⟨150,-73⟩ ⟨1,-15⟩ 2)) .skip)) (.splitY3 (.leaf ⟨124,-16⟩ ⟨109,-67⟩ ⟨3,-15⟩ 2) (.splitX3 (.leaf ⟨65,33⟩ ⟨154,0⟩ ⟨10,-13⟩ 4) (.splitX2 .skip (.leaf ⟨50,23⟩ ⟨116,0⟩ ⟨9,-12⟩ 3))))))
private theorem c_16 : checkTwoVarTree true (884736) (376832) (32768) (16384) (294912) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (884736) (360448) (32768) (32768) (294912) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (851968) (360448) (65536) (32768) (294912) (950272) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (851968) (327680) (65536) (65536) (294912) (950272) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨3,-14⟩ 3) .skip) .skip)) (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨152,-8⟩ ⟨100,-53⟩ ⟨4,-23⟩ 2) (.splitY2 .skip (.leaf ⟨57,28⟩ ⟨56,0⟩ ⟨9,-9⟩ 3)))) (.splitX2 .skip (.splitX3 (.leaf ⟨128,-8⟩ ⟨114,-65⟩ ⟨4,-15⟩ 2) (.splitY2 (.leaf ⟨144,-2⟩ ⟨119,-64⟩ ⟨8,-33⟩ 4) (.leaf ⟨126,-2⟩ ⟨120,-65⟩ ⟨9,-31⟩ 4))))) .skip)))
private theorem c_20 : checkTwoVarTree true (851968) (327680) (65536) (65536) (360448) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (851968) (327680) (65536) (65536) (327680) (950272) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (851968) (327680) (65536) (65536) (327680) (1015808) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (851968) (327680) (65536) (65536) (327680) (983040) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨68,45⟩ ⟨96,16⟩ ⟨19,-13⟩ 3))))) .skip) .skip))) .skip) .skip)
private theorem c_24 : checkTwoVarTree true (851968) (327680) (65536) (65536) (458752) (983040) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (851968) (327680) (65536) (65536) (393216) (983040) (131072) (65536) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_12 t_25
private theorem c_26 : checkTwoVarTree true (851968) (327680) (65536) (65536) (393216) (917504) (131072) (131072) t_26 = true := combine_splitY3 (by decide) c_12 c_25
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 3))))
private theorem c_27 : checkTwoVarTree true (983040) (327680) (65536) (65536) (327680) (851968) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_28 : checkTwoVarTree true (983040) (327680) (65536) (65536) (458752) (819200) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨144,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 3) (.leaf ⟨119,47⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 2) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 2))))
private theorem c_29 : checkTwoVarTree true (983040) (327680) (65536) (65536) (425984) (884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨3,-6⟩ 6))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_30 : checkTwoVarTree true (983040) (294912) (65536) (32768) (491520) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨86,-2⟩ ⟨13,-6⟩ ⟨0,0⟩ 4))
private theorem c_31 : checkTwoVarTree true (950272) (360448) (32768) (32768) (491520) (868352) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨72,-4⟩ ⟨8,-3⟩ ⟨5,-13⟩ 2) (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨5,-13⟩ 2)) (.splitX2 (.leaf ⟨126,-8⟩ ⟨77,-38⟩ ⟨0,0⟩ 4) (.leaf ⟨119,46⟩ ⟨44,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨132,-6⟩ ⟨8,-4⟩ ⟨14,-31⟩ 7) (.leaf ⟨176,-16⟩ ⟨0,0⟩ ⟨11,-25⟩ 2)) (.splitX2 (.leaf ⟨119,48⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨119,46⟩ ⟨48,0⟩ ⟨0,0⟩ 3))))
private theorem c_32 : checkTwoVarTree true (950272) (360448) (32768) (32768) (491520) (901120) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (950272) (360448) (32768) (32768) (491520) (884736) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_34 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (491520) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (983040) (360448) (65536) (32768) (491520) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (983040) (327680) (65536) (65536) (491520) (884736) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX3 t_29 t_36
private theorem c_37 : checkTwoVarTree true (983040) (327680) (65536) (65536) (458752) (884736) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitY3 t_28 t_37
private theorem c_38 : checkTwoVarTree true (983040) (327680) (65536) (65536) (458752) (851968) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_28 c_37
private def t_39 : TwoVarTree := .splitX3 t_27 t_38
private theorem c_39 : checkTwoVarTree true (983040) (327680) (65536) (65536) (393216) (851968) (131072) (65536) t_39 = true := combine_splitX3 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨144,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,-1⟩ 1) (.splitX3 (.leaf ⟨137,52⟩ ⟨112,0⟩ ⟨8,-13⟩ 2) (.leaf ⟨118,-8⟩ ⟨103,-46⟩ ⟨3,-15⟩ 3))) (.leaf ⟨70,0⟩ ⟨26,-9⟩ ⟨0,0⟩ 2)))
private theorem c_40 : checkTwoVarTree true (950272) (294912) (32768) (32768) (294912) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨47,-12⟩ ⟨0,0⟩ ⟨0,-4⟩ 2) .skip) (.leaf ⟨124,0⟩ ⟨30,-9⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨60,0⟩ ⟨16,-5⟩ ⟨2,-7⟩ 3) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨90,33⟩ ⟨88,0⟩ ⟨10,-12⟩ 2))) .skip)) (.leaf ⟨62,21⟩ ⟨32,0⟩ ⟨0,0⟩ 4)))
private theorem c_41 : checkTwoVarTree true (950272) (294912) (32768) (32768) (360448) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (950272) (294912) (32768) (32768) (327680) (950272) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨136,0⟩ ⟨122,-39⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 .skip (.splitY3 (.leaf ⟨144,0⟩ ⟨125,-42⟩ ⟨3,-15⟩ 4) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨176,-24⟩ ⟨91,-44⟩ ⟨5,-27⟩ 6) .skip))))
private theorem c_43 : checkTwoVarTree true (950272) (294912) (32768) (32768) (327680) (1015808) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (950272) (294912) (32768) (32768) (327680) (983040) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨61,-19⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨121,-41⟩ ⟨0,0⟩ 8)))
private theorem c_45 : checkTwoVarTree true (1015808) (294912) (32768) (32768) (327680) (983040) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (983040) (294912) (65536) (32768) (327680) (983040) (65536) (65536) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨101,39⟩ ⟨136,0⟩ ⟨0,0⟩ 5) (.leaf ⟨85,36⟩ ⟨120,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨38,-2⟩ ⟨22,-9⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨51,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨119,46⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (950272) (360448) (32768) (32768) (294912) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨36,15⟩ ⟨28,1⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨102,43⟩ ⟨116,0⟩ ⟨12,-13⟩ 2)) (.leaf ⟨67,27⟩ ⟨100,0⟩ ⟨10,-12⟩ 7)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨51,12⟩ ⟨56,-8⟩ ⟨7,-9⟩ 2))))) (.leaf ⟨121,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_48 : checkTwoVarTree true (950272) (344064) (32768) (16384) (360448) (950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨152,0⟩ ⟨130,-59⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨67,28⟩ ⟨114,0⟩ ⟨10,-11⟩ 5) (.leaf ⟨71,21⟩ ⟨120,-12⟩ ⟨10,-15⟩ 4)) (.splitY2 (.splitX2 .skip (.leaf ⟨68,28⟩ ⟨90,0⟩ ⟨10,-11⟩ 2)) (.leaf ⟨59,24⟩ ⟨96,0⟩ ⟨10,-11⟩ 6)))) (.leaf ⟨119,46⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_49 : checkTwoVarTree true (950272) (376832) (32768) (16384) (360448) (950272) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (950272) (360448) (32768) (32768) (360448) (950272) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (950272) (360448) (32768) (32768) (327680) (950272) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨53,19⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨29,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨7,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6) (.leaf ⟨7,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) .skip)) (.leaf ⟨53,21⟩ ⟨112,0⟩ ⟨0,0⟩ 8))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨104,39⟩ ⟨104,0⟩ ⟨10,-12⟩ 7) .skip)) (.splitX2 .skip (.leaf ⟨53,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_52 : checkTwoVarTree true (950272) (360448) (32768) (32768) (327680) (1015808) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (950272) (360448) (32768) (32768) (327680) (983040) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨30,-11⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.leaf ⟨128,0⟩ ⟨119,-47⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 3) (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (327680) (983040) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (983040) (360448) (65536) (32768) (327680) (983040) (65536) (65536) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_46 t_55
private theorem c_56 : checkTwoVarTree true (983040) (327680) (65536) (65536) (327680) (983040) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_46 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-13⟩ 6) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨90,0⟩ ⟨28,-11⟩ ⟨5,-13⟩ 2) .skip) .skip) (.leaf ⟨64,0⟩ ⟨25,-10⟩ ⟨0,0⟩ 6))) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨5,-13⟩ 3) (.leaf ⟨200,-24⟩ ⟨17,-7⟩ ⟨14,-37⟩ 6)) .skip) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-13⟩ 3) .skip))))
private theorem c_57 : checkTwoVarTree true (983040) (294912) (65536) (32768) (458752) (950272) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨172,8⟩ ⟨84,-27⟩ ⟨12,-30⟩ 3) (.splitY2 .skip (.leaf ⟨160,-24⟩ ⟨76,-47⟩ ⟨10,-39⟩ 4))) .skip) (.leaf ⟨121,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨80,0⟩ ⟨57,-29⟩ ⟨4,-13⟩ 4) (.splitY2 (.leaf ⟨117,50⟩ ⟨88,0⟩ ⟨25,-22⟩ 4) (.leaf ⟨115,51⟩ ⟨104,0⟩ ⟨24,-21⟩ 4))) (.splitX3 (.splitY2 .skip (.leaf ⟨51,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip)) (.leaf ⟨119,46⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_58 : checkTwoVarTree true (950272) (360448) (32768) (32768) (425984) (950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨144,-8⟩ ⟨15,-7⟩ ⟨10,-25⟩ 2)) (.splitX2 .skip (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨10,-25⟩ 3))) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨148,-32⟩ ⟨69,-48⟩ ⟨12,-50⟩ 4)) .skip) .skip) (.leaf ⟨119,46⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_59 : checkTwoVarTree true (950272) (360448) (32768) (32768) (491520) (950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (950272) (360448) (32768) (32768) (458752) (950272) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-10⟩ 4) .skip)))
private theorem c_61 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (458752) (950272) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (983040) (360448) (65536) (32768) (458752) (950272) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (983040) (327680) (65536) (65536) (458752) (950272) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .skip
private theorem c_64 : checkTwoVarTree true (983040) (327680) (65536) (65536) (458752) (1015808) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (983040) (327680) (65536) (65536) (458752) (983040) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_56 t_65
private theorem c_66 : checkTwoVarTree true (983040) (327680) (65536) (65536) (393216) (983040) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_56 c_65
private def t_67 : TwoVarTree := .splitY3 t_39 t_66
private theorem c_67 : checkTwoVarTree true (983040) (327680) (65536) (65536) (393216) (917504) (131072) (131072) t_67 = true := combine_splitY3 (by decide) c_39 c_66
private def t_68 : TwoVarTree := .splitX2 t_26 t_67
private theorem c_68 : checkTwoVarTree true (917504) (327680) (131072) (65536) (393216) (917504) (131072) (131072) t_68 = true := combine_splitX2 (by decide) c_26 c_67

def s3_tree_177 : TwoVarTree := t_68
theorem s3_cert_177 : checkTwoVarTree true (917504) (327680) (131072) (65536) (393216) (917504) (131072) (131072) s3_tree_177 = true := c_68

end DualSmale
