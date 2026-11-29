import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-14⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨2,-7⟩ 2) .skip) (.splitY3 (.leaf ⟨112,0⟩ ⟨49,-30⟩ ⟨4,-15⟩ 1) (.splitX3 (.leaf ⟨120,0⟩ ⟨100,-59⟩ ⟨7,-28⟩ 3) .skip)))))
private theorem c_0 : checkTwoVarTree true (819200) (409600) (32768) (16384) (327680) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_1 : checkTwoVarTree true (819200) (442368) (32768) (16384) (327680) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨104,-75⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨103,-76⟩ ⟨0,0⟩ 7)) (.leaf ⟨120,0⟩ ⟨118,-71⟩ ⟨3,-15⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨126,-4⟩ ⟨89,-63⟩ ⟨8,-29⟩ 5) .skip) (.splitY3 (.leaf ⟨124,-2⟩ ⟨77,-50⟩ ⟨4,-15⟩ 1) (.splitX3 (.leaf ⟨112,-16⟩ ⟨99,-82⟩ ⟨7,-31⟩ 7) (.splitY2 (.leaf ⟨102,-16⟩ ⟨84,-78⟩ ⟨4,-33⟩ 6) (.leaf ⟨62,39⟩ ⟨108,0⟩ ⟨12,-10⟩ 2))))))
private theorem c_2 : checkTwoVarTree true (819200) (442368) (32768) (16384) (327680) (884736) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (819200) (442368) (32768) (16384) (327680) (851968) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (819200) (425984) (32768) (32768) (327680) (851968) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨148,-8⟩ ⟨80,-45⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨124,-16⟩ ⟨105,-73⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-14⟩ ⟨75,-46⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨168,0⟩ ⟨13,-7⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨135,73⟩ ⟨128,2⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,3⟩ ⟨7,0⟩ ⟨0,0⟩ 3) (.leaf ⟨127,64⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_5 : checkTwoVarTree true (884736) (425984) (32768) (32768) (327680) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (851968) (425984) (65536) (32768) (327680) (851968) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨7,-14⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨13,-27⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-49⟩ 4)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨124,-4⟩ ⟨28,-19⟩ ⟨23,-46⟩ 2)))))) (.splitX3 (.leaf ⟨92,0⟩ ⟨13,-7⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨112,-8⟩ ⟨26,-15⟩ ⟨0,0⟩ 3) (.leaf ⟨115,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_7 : checkTwoVarTree true (851968) (425984) (65536) (32768) (458752) (819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨54,0⟩ ⟨17,-10⟩ ⟨5,-14⟩ 3) (.leaf ⟨106,-8⟩ ⟨50,-34⟩ ⟨10,-27⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨24,-21⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨77,52⟩ ⟨108,0⟩ ⟨0,0⟩ 6))) .skip)
private theorem c_8 : checkTwoVarTree true (819200) (425984) (32768) (32768) (425984) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,-12⟩ ⟨75,-50⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨140,-8⟩ ⟨108,-71⟩ ⟨8,-31⟩ 3) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨38,21⟩ ⟨42,0⟩ ⟨12,-8⟩ 2))))) (.splitY2 (.leaf ⟨119,58⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨68,0⟩ ⟨65,-33⟩ ⟨0,0⟩ 4)))
private theorem c_9 : checkTwoVarTree true (884736) (409600) (32768) (16384) (425984) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨61,35⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨132,0⟩ ⟨125,-74⟩ ⟨14,-35⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨112,-8⟩ ⟨107,-70⟩ ⟨10,-30⟩ 2)) (.splitX2 (.leaf ⟨79,45⟩ ⟨122,0⟩ ⟨26,-19⟩ 2) (.leaf ⟨80,41⟩ ⟨104,0⟩ ⟨26,-19⟩ 2))))) (.leaf ⟨41,20⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_10 : checkTwoVarTree true (884736) (442368) (32768) (16384) (425984) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (884736) (425984) (32768) (32768) (425984) (884736) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (851968) (425984) (65536) (32768) (425984) (884736) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,-12⟩ ⟨99,-76⟩ ⟨11,-30⟩ 2))))) .skip) .skip)
private theorem c_13 : checkTwoVarTree true (819200) (425984) (32768) (32768) (491520) (884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨142,0⟩ ⟨83,-48⟩ ⟨5,-14⟩ 2) .skip) .skip) (.splitY3 (.leaf ⟨129,65⟩ ⟨112,2⟩ ⟨0,0⟩ 7) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨115,53⟩ ⟨96,0⟩ ⟨25,-20⟩ 2)) (.splitX2 (.leaf ⟨65,31⟩ ⟨66,0⟩ ⟨20,-15⟩ 3) (.leaf ⟨117,54⟩ ⟨112,0⟩ ⟨25,-19⟩ 2))) .skip)))
private theorem c_14 : checkTwoVarTree true (884736) (409600) (32768) (16384) (491520) (884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨57,25⟩ ⟨48,-4⟩ ⟨11,-9⟩ 3) (.splitY2 (.leaf ⟨127,72⟩ ⟨80,0⟩ ⟨54,-35⟩ 4) (.splitX2 .skip (.leaf ⟨62,-6⟩ ⟨54,-34⟩ ⟨3,-7⟩ 2)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨48,25⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_15 : checkTwoVarTree true (868352) (442368) (16384) (16384) (491520) (884736) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨33,-2⟩ ⟨27,-16⟩ ⟨0,0⟩ 6) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨76,0⟩ ⟨55,-33⟩ ⟨14,-30⟩ 8) (.leaf ⟨144,-16⟩ ⟨120,-77⟩ ⟨10,-30⟩ 2)) (.splitX2 (.leaf ⟨73,41⟩ ⟨88,4⟩ ⟨26,-18⟩ 2) (.leaf ⟨98,48⟩ ⟨128,-4⟩ ⟨12,-9⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨131,60⟩ ⟨96,0⟩ ⟨52,-37⟩ 3)) (.splitX2 .skip (.leaf ⟨115,41⟩ ⟨80,-8⟩ ⟨49,-42⟩ 6)))))
private theorem c_16 : checkTwoVarTree true (901120) (442368) (16384) (16384) (491520) (884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (884736) (442368) (32768) (16384) (491520) (884736) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (884736) (425984) (32768) (32768) (491520) (884736) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (851968) (425984) (65536) (32768) (491520) (884736) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitX3 t_12 t_19
private theorem c_20 : checkTwoVarTree true (851968) (425984) (65536) (32768) (458752) (884736) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitY3 t_7 t_20
private theorem c_21 : checkTwoVarTree true (851968) (425984) (65536) (32768) (458752) (851968) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_7 c_20
private def t_22 : TwoVarTree := .splitX3 t_6 t_21
private theorem c_22 : checkTwoVarTree true (851968) (425984) (65536) (32768) (393216) (851968) (131072) (65536) t_22 = true := combine_splitX3 (by decide) c_6 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨56,0⟩ ⟨81,-57⟩ ⟨1,-14⟩ 2)) .skip) (.splitX3 (.leaf ⟨46,29⟩ ⟨116,0⟩ ⟨10,-12⟩ 3) (.splitX2 .skip (.leaf ⟨46,23⟩ ⟨116,-8⟩ ⟨10,-11⟩ 2)))))) .skip)
private theorem c_23 : checkTwoVarTree true (819200) (425984) (32768) (32768) (294912) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨24,15⟩ ⟨52,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨104,0⟩ ⟨151,-92⟩ ⟨3,-17⟩ 4) .skip))
private theorem c_24 : checkTwoVarTree true (868352) (409600) (16384) (16384) (294912) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨136,-16⟩ ⟨124,-85⟩ ⟨3,-15⟩ 2) (.splitX3 (.leaf ⟨27,14⟩ ⟨84,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨14,6⟩ ⟨43,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨120,-4⟩ ⟨127,-70⟩ ⟨2,-15⟩ 2) (.splitX3 (.leaf ⟨27,13⟩ ⟨86,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨27,13⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨28,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))))
private theorem c_25 : checkTwoVarTree true (901120) (409600) (16384) (16384) (294912) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (884736) (409600) (32768) (16384) (294912) (950272) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨96,0⟩ ⟨146,-93⟩ ⟨3,-17⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨27,15⟩ ⟨118,2⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨53,31⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨27,14⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨31,18⟩ ⟨114,4⟩ ⟨11,-11⟩ 4)))))) (.splitY2 (.splitY3 (.leaf ⟨25,12⟩ ⟨44,0⟩ ⟨0,0⟩ 2) (.leaf ⟨27,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨27,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_27 : checkTwoVarTree true (884736) (442368) (32768) (16384) (294912) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (884736) (425984) (32768) (32768) (294912) (950272) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_23 t_28
private theorem c_29 : checkTwoVarTree true (851968) (425984) (65536) (32768) (294912) (950272) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (819200) (425984) (32768) (32768) (360448) (950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨50,0⟩ ⟨63,-36⟩ ⟨4,-13⟩ 3)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨112,-16⟩ ⟨145,-105⟩ ⟨5,-32⟩ 2)) .skip)) .skip) (.splitY2 (.splitY3 (.leaf ⟨49,22⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨55,27⟩ ⟨116,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨44,29⟩ ⟨122,16⟩ ⟨15,-11⟩ 5)) .skip))))
private theorem c_31 : checkTwoVarTree true (884736) (409600) (32768) (16384) (360448) (950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨48,26⟩ ⟨102,0⟩ ⟨12,-11⟩ 4) (.splitX2 .skip (.leaf ⟨48,26⟩ ⟨102,0⟩ ⟨13,-11⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨48,25⟩ ⟨108,0⟩ ⟨11,-11⟩ 3) (.splitX2 .skip (.leaf ⟨48,25⟩ ⟨98,0⟩ ⟨15,-15⟩ 3))) .skip))
private theorem c_32 : checkTwoVarTree true (868352) (442368) (16384) (16384) (360448) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨49,24⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨44,29⟩ ⟨124,16⟩ ⟨15,-11⟩ 3)) (.splitX2 .skip (.leaf ⟨47,32⟩ ⟨114,16⟩ ⟨19,-14⟩ 5)))) (.splitY3 (.leaf ⟨49,25⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨31,18⟩ ⟨98,0⟩ ⟨11,-10⟩ 6) (.leaf ⟨14,7⟩ ⟨48,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨18,11⟩ ⟨44,4⟩ ⟨7,-6⟩ 4)))))
private theorem c_33 : checkTwoVarTree true (901120) (442368) (16384) (16384) (360448) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (884736) (442368) (32768) (16384) (360448) (950272) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (884736) (425984) (32768) (32768) (360448) (950272) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (851968) (425984) (65536) (32768) (360448) (950272) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX3 t_29 t_36
private theorem c_37 : checkTwoVarTree true (851968) (425984) (65536) (32768) (327680) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_29 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨70,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨68,0⟩ ⟨0,0⟩ 2)) .skip) .skip))))) .skip)
private theorem c_38 : checkTwoVarTree true (851968) (425984) (65536) (32768) (327680) (1015808) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (851968) (425984) (65536) (32768) (327680) (983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (819200) (425984) (32768) (32768) (425984) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨41,19⟩ ⟨62,0⟩ ⟨8,-7⟩ 2)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨66,31⟩ ⟨110,0⟩ ⟨12,-10⟩ 2)) (.splitX2 .skip (.leaf ⟨74,35⟩ ⟨128,-2⟩ ⟨11,-9⟩ 3)))) .skip))
private theorem c_41 : checkTwoVarTree true (884736) (409600) (32768) (16384) (425984) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨49,24⟩ ⟨96,-2⟩ ⟨12,-10⟩ 3) (.leaf ⟨25,12⟩ ⟨38,0⟩ ⟨8,-7⟩ 5)) (.splitX2 (.leaf ⟨49,25⟩ ⟨102,0⟩ ⟨12,-10⟩ 2) (.leaf ⟨31,15⟩ ⟨56,-2⟩ ⟨6,-5⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨25,12⟩ ⟨36,0⟩ ⟨8,-7⟩ 3)) (.splitX2 .skip (.leaf ⟨74,37⟩ ⟨116,0⟩ ⟨25,-20⟩ 2)))) .skip))
private theorem c_42 : checkTwoVarTree true (884736) (442368) (32768) (16384) (425984) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (884736) (425984) (32768) (32768) (425984) (950272) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (851968) (425984) (65536) (32768) (425984) (950272) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨66,33⟩ ⟨88,0⟩ ⟨26,-19⟩ 2))) .skip) .skip))))
private theorem c_45 : checkTwoVarTree true (851968) (425984) (65536) (32768) (491520) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (851968) (425984) (65536) (32768) (458752) (950272) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (851968) (425984) (65536) (32768) (458752) (1015808) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (851968) (425984) (65536) (32768) (458752) (983040) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_39 t_48
private theorem c_49 : checkTwoVarTree true (851968) (425984) (65536) (32768) (393216) (983040) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_39 c_48
private def t_50 : TwoVarTree := .splitY3 t_22 t_49
private theorem c_50 : checkTwoVarTree true (851968) (425984) (65536) (32768) (393216) (917504) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_22 c_49
private def t_51 : TwoVarTree := (.leaf ⟨100,0⟩ ⟨45,-33⟩ ⟨0,0⟩ 2)
private theorem c_51 : checkTwoVarTree true (819200) (475136) (32768) (16384) (327680) (819200) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨111,80⟩ ⟨120,0⟩ ⟨13,-11⟩ 1) (.leaf ⟨22,15⟩ ⟨52,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨44,39⟩ ⟨108,12⟩ ⟨0,0⟩ 2)) (.leaf ⟨77,47⟩ ⟨136,0⟩ ⟨0,0⟩ 2))
private theorem c_52 : checkTwoVarTree true (819200) (475136) (32768) (16384) (294912) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,-14⟩ ⟨109,-88⟩ ⟨7,-31⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨26,19⟩ ⟨48,0⟩ ⟨8,-7⟩ 5) (.leaf ⟨22,17⟩ ⟨58,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨45,31⟩ ⟨102,0⟩ ⟨14,-9⟩ 2))))) (.splitY3 (.leaf ⟨128,-8⟩ ⟨113,-83⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨112,-4⟩ ⟨117,-88⟩ ⟨9,-32⟩ 3) (.leaf ⟨48,0⟩ ⟨57,-41⟩ ⟨3,-13⟩ 3))))
private theorem c_53 : checkTwoVarTree true (819200) (475136) (32768) (16384) (360448) (884736) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (819200) (475136) (32768) (16384) (327680) (884736) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree true (819200) (475136) (32768) (16384) (327680) (851968) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.leaf ⟨117,83⟩ ⟨112,0⟩ ⟨0,0⟩ 2)
private theorem c_56 : checkTwoVarTree true (819200) (507904) (32768) (16384) (327680) (819200) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.leaf ⟨22,17⟩ ⟨55,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,16⟩ ⟨48,0⟩ ⟨0,0⟩ 2))
private theorem c_57 : checkTwoVarTree true (819200) (507904) (32768) (16384) (294912) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨112,-16⟩ ⟨99,-90⟩ ⟨7,-31⟩ 2) (.splitX3 (.leaf ⟨96,-8⟩ ⟨122,-115⟩ ⟨8,-32⟩ 3) (.splitX2 .skip (.leaf ⟨45,31⟩ ⟨102,0⟩ ⟨16,-12⟩ 2)))) (.splitY3 (.leaf ⟨74,55⟩ ⟨128,4⟩ ⟨14,-10⟩ 1) (.splitX3 (.leaf ⟨18,14⟩ ⟨46,0⟩ ⟨4,-3⟩ 2) (.leaf ⟨38,43⟩ ⟨112,20⟩ ⟨20,-8⟩ 3)))) (.leaf ⟨23,14⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_58 : checkTwoVarTree true (819200) (507904) (32768) (16384) (360448) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (819200) (507904) (32768) (16384) (327680) (884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (819200) (507904) (32768) (16384) (327680) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (819200) (491520) (32768) (32768) (327680) (851968) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨114,-2⟩ ⟨27,-16⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨136,-8⟩ ⟨118,-75⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨64,39⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨99,55⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨163,96⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨31,0⟩ ⟨33,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨49,28⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_62 : checkTwoVarTree true (884736) (491520) (32768) (32768) (327680) (851968) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (851968) (491520) (65536) (32768) (327680) (851968) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.leaf ⟨56,-8⟩ ⟨32,-29⟩ ⟨0,0⟩ 8) (.splitX2 (.splitY3 (.leaf ⟨130,-16⟩ ⟨69,-58⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨120,-16⟩ ⟨89,-84⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,2⟩ ⟨12,-9⟩ ⟨43,-76⟩ 3) .skip))) (.leaf ⟨64,0⟩ ⟨51,-39⟩ ⟨0,0⟩ 5)))
private theorem c_64 : checkTwoVarTree true (819200) (475136) (32768) (16384) (458752) (819200) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨96,-85⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨31,23⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨103,-85⟩ ⟨7,-14⟩ 2) (.splitY3 (.leaf ⟨49,137⟩ ⟨13,9⟩ ⟨128,20⟩ 7) (.splitX3 (.leaf ⟨132,-16⟩ ⟨26,-26⟩ ⟨37,-111⟩ 3) .skip)))) (.leaf ⟨77,46⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (819200) (507904) (32768) (16384) (458752) (819200) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (819200) (491520) (32768) (32768) (458752) (819200) (65536) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨80,0⟩ ⟨63,-43⟩ ⟨11,-28⟩ 3) (.splitY2 .skip (.leaf ⟨37,26⟩ ⟨58,0⟩ ⟨13,-7⟩ 4))) .skip) (.splitY2 (.splitY3 (.leaf ⟨120,-16⟩ ⟨92,-80⟩ ⟨9,-31⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨23,15⟩ ⟨38,0⟩ ⟨9,-6⟩ 3)) .skip)) (.splitY3 (.leaf ⟨128,0⟩ ⟨115,-81⟩ ⟨13,-31⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨61,39⟩ ⟨120,0⟩ ⟨26,-18⟩ 3) (.leaf ⟨56,32⟩ ⟨112,-4⟩ ⟨12,-9⟩ 2)) (.splitX2 .skip (.leaf ⟨14,9⟩ ⟨32,1⟩ ⟨3,-2⟩ 6))))))
private theorem c_67 : checkTwoVarTree true (819200) (475136) (32768) (16384) (425984) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨142,-16⟩ ⟨109,-100⟩ ⟨15,-62⟩ 3) (.leaf ⟨60,43⟩ ⟨80,0⟩ ⟨35,-21⟩ 6)) .skip) (.splitY3 (.splitX3 (.leaf ⟨136,-16⟩ ⟨116,-105⟩ ⟨15,-62⟩ 2) (.leaf ⟨22,17⟩ ⟨52,2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨54,42⟩ ⟨128,6⟩ ⟨13,-8⟩ 1) .skip)) .skip)))
private theorem c_68 : checkTwoVarTree true (802816) (507904) (16384) (16384) (425984) (884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨77,50⟩ ⟨124,-2⟩ ⟨12,-9⟩ 2) (.splitX3 (.leaf ⟨55,37⟩ ⟨126,2⟩ ⟨14,-9⟩ 4) (.splitX2 .skip (.leaf ⟨62,45⟩ ⟨120,8⟩ ⟨35,-20⟩ 3)))) (.splitY3 (.leaf ⟨23,16⟩ ⟨46,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨54,34⟩ ⟨128,-4⟩ ⟨13,-8⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨61,44⟩ ⟨118,4⟩ ⟨31,-17⟩ 2) .skip) (.leaf ⟨23,16⟩ ⟨50,0⟩ ⟨10,-6⟩ 2)))))
private theorem c_69 : checkTwoVarTree true (835584) (507904) (16384) (16384) (425984) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (819200) (507904) (32768) (16384) (425984) (884736) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (819200) (491520) (32768) (32768) (425984) (884736) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨72,0⟩ ⟨51,-39⟩ ⟨10,-26⟩ 4) (.leaf ⟨144,0⟩ ⟨113,-78⟩ ⟨31,-60⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨64,-8⟩ ⟨34,-28⟩ ⟨15,-35⟩ 2) .skip))))
private theorem c_72 : checkTwoVarTree true (819200) (475136) (32768) (16384) (491520) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨77,52⟩ ⟨104,0⟩ ⟨56,-31⟩ 3))) .skip) (.splitX3 (.splitY2 (.leaf ⟨128,-8⟩ ⟨105,-79⟩ ⟨27,-60⟩ 3) (.leaf ⟨35,26⟩ ⟨56,4⟩ ⟨14,-8⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨85,46⟩ ⟨126,-8⟩ ⟨13,-8⟩ 3) .skip) (.splitX2 (.leaf ⟨77,52⟩ ⟨100,0⟩ ⟨57,-30⟩ 5) (.leaf ⟨47,30⟩ ⟨44,0⟩ ⟨40,-22⟩ 6)))))
private theorem c_73 : checkTwoVarTree true (819200) (507904) (32768) (16384) (491520) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (819200) (491520) (32768) (32768) (491520) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨55,37⟩ ⟨98,0⟩ ⟨27,-16⟩ 2) .skip))))) .skip)
private theorem c_75 : checkTwoVarTree true (819200) (491520) (32768) (32768) (491520) (901120) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (819200) (491520) (32768) (32768) (491520) (884736) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX3 t_71 t_76
private theorem c_77 : checkTwoVarTree true (819200) (491520) (32768) (32768) (458752) (884736) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY3 t_66 t_77
private theorem c_78 : checkTwoVarTree true (819200) (491520) (32768) (32768) (458752) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_66 c_77
private def t_79 : TwoVarTree := (.splitX3 (.leaf ⟨128,-10⟩ ⟨42,-29⟩ ⟨0,0⟩ 1) (.leaf ⟨113,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_79 : checkTwoVarTree true (884736) (475136) (32768) (16384) (458752) (819200) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨136,-4⟩ ⟨128,-75⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨112,-4⟩ ⟨120,-75⟩ ⟨11,-31⟩ 2) (.leaf ⟨24,13⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨20,13⟩ ⟨28,1⟩ ⟨0,0⟩ 1) (.leaf ⟨48,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨75,53⟩ ⟨128,16⟩ ⟨0,0⟩ 7))
private theorem c_80 : checkTwoVarTree true (884736) (475136) (32768) (16384) (425984) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.leaf ⟨144,-8⟩ ⟨117,-73⟩ ⟨14,-30⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨74,-4⟩ ⟨53,-36⟩ ⟨13,-27⟩ 2) (.leaf ⟨128,-16⟩ ⟨113,-84⟩ ⟨5,-14⟩ 2)) (.splitX2 (.leaf ⟨95,53⟩ ⟨120,-4⟩ ⟨27,-16⟩ 2) (.leaf ⟨126,-16⟩ ⟨102,-77⟩ ⟨11,-30⟩ 2))))
private theorem c_81 : checkTwoVarTree true (868352) (475136) (16384) (16384) (491520) (868352) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨40,21⟩ ⟨52,-2⟩ ⟨19,-13⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨63,37⟩ ⟨88,0⟩ ⟨27,-17⟩ 2) .skip) (.leaf ⟨64,37⟩ ⟨102,0⟩ ⟨27,-17⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨48,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_82 : checkTwoVarTree true (868352) (475136) (16384) (16384) (491520) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (868352) (475136) (16384) (16384) (491520) (884736) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨106,55⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨49,26⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨73,50⟩ ⟨96,8⟩ ⟨34,-17⟩ 4) (.leaf ⟨41,21⟩ ⟨38,0⟩ ⟨19,-13⟩ 3)))) (.splitY3 (.leaf ⟨49,18⟩ ⟨60,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨49,27⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_84 : checkTwoVarTree true (901120) (475136) (16384) (16384) (491520) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (884736) (475136) (32768) (16384) (491520) (884736) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_80 t_85
private theorem c_86 : checkTwoVarTree true (884736) (475136) (32768) (16384) (458752) (884736) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .splitY3 t_79 t_86
private theorem c_87 : checkTwoVarTree true (884736) (475136) (32768) (16384) (458752) (851968) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_79 c_86
private def t_88 : TwoVarTree := (.splitX3 (.leaf ⟨136,-16⟩ ⟨61,-48⟩ ⟨0,0⟩ 1) (.leaf ⟨111,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_88 : checkTwoVarTree true (884736) (507904) (32768) (16384) (458752) (819200) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨48,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,7⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨49,28⟩ ⟨88,0⟩ ⟨0,0⟩ 3))
private theorem c_89 : checkTwoVarTree true (884736) (507904) (32768) (16384) (425984) (884736) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.leaf ⟨48,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨32,0⟩ ⟨0,0⟩ 2))
private theorem c_90 : checkTwoVarTree true (868352) (507904) (16384) (16384) (491520) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨63,39⟩ ⟨120,0⟩ ⟨31,-19⟩ 5) (.leaf ⟨56,32⟩ ⟨92,0⟩ ⟨27,-17⟩ 3)) (.splitX2 (.leaf ⟨55,33⟩ ⟨114,0⟩ ⟨27,-16⟩ 3) (.leaf ⟨55,32⟩ ⟨98,0⟩ ⟨27,-17⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨56,32⟩ ⟨94,0⟩ ⟨27,-16⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨55,33⟩ ⟨100,0⟩ ⟨27,-15⟩ 2) .skip) (.leaf ⟨55,32⟩ ⟨100,0⟩ ⟨27,-16⟩ 3))))
private theorem c_91 : checkTwoVarTree true (868352) (507904) (16384) (16384) (491520) (901120) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (868352) (507904) (16384) (16384) (491520) (884736) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.leaf ⟨49,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨49,28⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_93 : checkTwoVarTree true (901120) (507904) (16384) (16384) (491520) (884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (884736) (507904) (32768) (16384) (491520) (884736) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree true (884736) (507904) (32768) (16384) (458752) (884736) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY3 t_88 t_95
private theorem c_96 : checkTwoVarTree true (884736) (507904) (32768) (16384) (458752) (851968) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_88 c_95
private def t_97 : TwoVarTree := .splitY2 t_87 t_96
private theorem c_97 : checkTwoVarTree true (884736) (491520) (32768) (32768) (458752) (851968) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_87 c_96
private def t_98 : TwoVarTree := .splitX2 t_78 t_97
private theorem c_98 : checkTwoVarTree true (851968) (491520) (65536) (32768) (458752) (851968) (65536) (65536) t_98 = true := combine_splitX2 (by decide) c_78 c_97
private def t_99 : TwoVarTree := .splitX3 t_63 t_98
private theorem c_99 : checkTwoVarTree true (851968) (491520) (65536) (32768) (393216) (851968) (131072) (65536) t_99 = true := combine_splitX3 (by decide) c_63 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨33,27⟩ ⟨112,8⟩ ⟨11,-10⟩ 3)) .skip)) (.splitY2 (.splitX3 (.leaf ⟨27,17⟩ ⟨72,0⟩ ⟨6,-7⟩ 3) (.splitX2 .skip (.leaf ⟨23,13⟩ ⟨62,0⟩ ⟨7,-7⟩ 3))) (.splitX3 (.leaf ⟨26,17⟩ ⟨86,0⟩ ⟨0,0⟩ 2) (.leaf ⟨42,31⟩ ⟨128,4⟩ ⟨12,-10⟩ 3)))) .skip)
private theorem c_100 : checkTwoVarTree true (819200) (475136) (32768) (16384) (294912) (950272) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨25,19⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨25,15⟩ ⟨98,-8⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨25,16⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨29,20⟩ ⟨100,0⟩ ⟨12,-10⟩ 4)))) .skip)
private theorem c_101 : checkTwoVarTree true (802816) (507904) (16384) (16384) (294912) (950272) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨26,17⟩ ⟨96,-2⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨72,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY3 (.leaf ⟨13,9⟩ ⟨50,1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,4⟩ ⟨35,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3)))))
private theorem c_102 : checkTwoVarTree true (835584) (507904) (16384) (16384) (294912) (950272) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (819200) (507904) (32768) (16384) (294912) (950272) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (819200) (491520) (32768) (32768) (294912) (950272) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨32,19⟩ ⟨86,0⟩ ⟨11,-10⟩ 4)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨34,23⟩ ⟨96,0⟩ ⟨12,-10⟩ 3)) .skip))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨25,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨30,19⟩ ⟨84,0⟩ ⟨12,-10⟩ 3)) (.splitX2 .skip (.leaf ⟨26,17⟩ ⟨78,2⟩ ⟨12,-9⟩ 3))) (.splitX3 (.leaf ⟨13,8⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨25,16⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨27,17⟩ ⟨84,0⟩ ⟨12,-9⟩ 2)))))) .skip)
private theorem c_105 : checkTwoVarTree true (819200) (491520) (32768) (32768) (360448) (950272) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (819200) (491520) (32768) (32768) (327680) (950272) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (819200) (491520) (32768) (32768) (327680) (1015808) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (819200) (491520) (32768) (32768) (327680) (983040) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨8,5⟩ ⟨22,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨13,8⟩ ⟨67,1⟩ ⟨0,0⟩ 3) (.leaf ⟨27,14⟩ ⟨108,-8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨27,16⟩ ⟨126,2⟩ ⟨0,0⟩ 3))))
private theorem c_109 : checkTwoVarTree true (868352) (466944) (16384) (8192) (294912) (950272) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.leaf ⟨43,27⟩ ⟨124,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨30,19⟩ ⟨126,0⟩ ⟨8,-8⟩ 2) (.leaf ⟨9,5⟩ ⟨38,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨29,17⟩ ⟨106,0⟩ ⟨11,-10⟩ 4))))
private theorem c_110 : checkTwoVarTree true (868352) (483328) (16384) (8192) (294912) (950272) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (868352) (475136) (16384) (16384) (294912) (950272) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.leaf ⟨27,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_112 : checkTwoVarTree true (901120) (475136) (16384) (16384) (294912) (950272) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (884736) (475136) (32768) (16384) (294912) (950272) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨24,13⟩ ⟨54,0⟩ ⟨7,-7⟩ 3) (.splitX2 (.leaf ⟨44,33⟩ ⟨120,14⟩ ⟨18,-11⟩ 3) (.leaf ⟨24,13⟩ ⟨52,-2⟩ ⟨7,-7⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨19,12⟩ ⟨46,2⟩ ⟨6,-5⟩ 2) (.leaf ⟨26,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨27,15⟩ ⟨104,0⟩ ⟨11,-11⟩ 4)) .skip)))
private theorem c_114 : checkTwoVarTree true (868352) (475136) (16384) (16384) (360448) (950272) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨49,26⟩ ⟨118,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨27,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_115 : checkTwoVarTree true (901120) (475136) (16384) (16384) (360448) (950272) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (884736) (475136) (32768) (16384) (360448) (950272) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX3 t_113 t_116
private theorem c_117 : checkTwoVarTree true (884736) (475136) (32768) (16384) (327680) (950272) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_113 c_116
private def t_118 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨28,15⟩ ⟨98,0⟩ ⟨11,-10⟩ 2)) .skip)) .skip)))
private theorem c_118 : checkTwoVarTree true (884736) (475136) (32768) (16384) (327680) (1015808) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (884736) (475136) (32768) (16384) (327680) (983040) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,15⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨31,19⟩ ⟨122,0⟩ ⟨11,-11⟩ 5) (.splitX2 (.leaf ⟨25,15⟩ ⟨110,0⟩ ⟨11,-10⟩ 5) (.leaf ⟨27,15⟩ ⟨102,0⟩ ⟨11,-10⟩ 3)))) (.splitY3 (.leaf ⟨27,16⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨66,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_120 : checkTwoVarTree true (884736) (507904) (32768) (16384) (294912) (950272) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨28,18⟩ ⟨128,0⟩ ⟨15,-12⟩ 8)) (.leaf ⟨28,16⟩ ⟨112,-2⟩ ⟨11,-10⟩ 2)) (.splitX2 .skip (.leaf ⟨27,15⟩ ⟨100,0⟩ ⟨12,-10⟩ 3)))) (.splitY3 (.leaf ⟨27,16⟩ ⟨94,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨27,17⟩ ⟨128,0⟩ ⟨12,-9⟩ 3) (.leaf ⟨27,16⟩ ⟨108,0⟩ ⟨13,-11⟩ 3)) (.splitX2 .skip (.leaf ⟨27,16⟩ ⟨102,0⟩ ⟨12,-9⟩ 2)))))
private theorem c_121 : checkTwoVarTree true (868352) (507904) (16384) (16384) (360448) (950272) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_122 : checkTwoVarTree true (901120) (507904) (16384) (16384) (360448) (950272) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (884736) (507904) (32768) (16384) (360448) (950272) (32768) (32768) t_123 = true := combine_splitX2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX3 t_120 t_123
private theorem c_124 : checkTwoVarTree true (884736) (507904) (32768) (16384) (327680) (950272) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_120 c_123
private def t_125 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨96,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨17,12⟩ ⟨96,4⟩ ⟨11,-10⟩ 4))) .skip)) (.splitY2 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_125 : checkTwoVarTree true (884736) (507904) (32768) (16384) (294912) (1015808) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨27,15⟩ ⟨104,0⟩ ⟨13,-11⟩ 3) (.leaf ⟨28,16⟩ ⟨112,0⟩ ⟨11,-10⟩ 2)) (.splitY2 (.leaf ⟨28,15⟩ ⟨96,0⟩ ⟨17,-14⟩ 4) (.leaf ⟨28,16⟩ ⟨104,0⟩ ⟨14,-11⟩ 2))) .skip))
private theorem c_126 : checkTwoVarTree true (884736) (507904) (32768) (16384) (360448) (1015808) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree true (884736) (507904) (32768) (16384) (327680) (1015808) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitY3 t_124 t_127
private theorem c_128 : checkTwoVarTree true (884736) (507904) (32768) (16384) (327680) (983040) (65536) (65536) t_128 = true := combine_splitY3 (by decide) c_124 c_127
private def t_129 : TwoVarTree := .splitY2 t_119 t_128
private theorem c_129 : checkTwoVarTree true (884736) (491520) (32768) (32768) (327680) (983040) (65536) (65536) t_129 = true := combine_splitY2 (by decide) c_119 c_128
private def t_130 : TwoVarTree := .splitX2 t_108 t_129
private theorem c_130 : checkTwoVarTree true (851968) (491520) (65536) (32768) (327680) (983040) (65536) (65536) t_130 = true := combine_splitX2 (by decide) c_108 c_129
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨13,8⟩ ⟨32,0⟩ ⟨8,-5⟩ 3) .skip))))) .skip) .skip) .skip) .skip)
private theorem c_131 : checkTwoVarTree true (819200) (491520) (32768) (32768) (458752) (983040) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨43,26⟩ ⟨108,0⟩ ⟨12,-9⟩ 7)) (.splitX2 .skip (.leaf ⟨28,17⟩ ⟨68,2⟩ ⟨12,-9⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨56,31⟩ ⟨136,0⟩ ⟨12,-9⟩ 2) .skip)))) .skip)
private theorem c_132 : checkTwoVarTree true (868352) (475136) (16384) (16384) (425984) (950272) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨49,26⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨56,30⟩ ⟨128,0⟩ ⟨12,-9⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨65,26⟩ ⟨116,-16⟩ ⟨23,-22⟩ 3) (.leaf ⟨25,13⟩ ⟨42,0⟩ ⟨9,-7⟩ 2)) (.splitX2 (.leaf ⟨28,15⟩ ⟨58,0⟩ ⟨12,-9⟩ 2) (.leaf ⟨57,30⟩ ⟨124,0⟩ ⟨12,-9⟩ 2)))) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨14,7⟩ ⟨34,0⟩ ⟨7,-6⟩ 5)) (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_133 : checkTwoVarTree true (901120) (475136) (16384) (16384) (425984) (950272) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (884736) (475136) (32768) (16384) (425984) (950272) (32768) (32768) t_134 = true := combine_splitX2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨26,15⟩ ⟨74,0⟩ ⟨12,-9⟩ 5) (.leaf ⟨27,15⟩ ⟨68,0⟩ ⟨12,-9⟩ 2)) (.leaf ⟨13,8⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 .skip (.leaf ⟨43,27⟩ ⟨98,0⟩ ⟨26,-18⟩ 5)) (.splitX2 (.leaf ⟨13,8⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨28,18⟩ ⟨76,0⟩ ⟨13,-8⟩ 2)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨28,16⟩ ⟨96,-2⟩ ⟨12,-9⟩ 2))) .skip))
private theorem c_135 : checkTwoVarTree true (868352) (507904) (16384) (16384) (425984) (950272) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨29,16⟩ ⟨88,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_136 : checkTwoVarTree true (901120) (507904) (16384) (16384) (425984) (950272) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (884736) (507904) (32768) (16384) (425984) (950272) (32768) (32768) t_137 = true := combine_splitX2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitY2 t_134 t_137
private theorem c_138 : checkTwoVarTree true (884736) (491520) (32768) (32768) (425984) (950272) (32768) (32768) t_138 = true := combine_splitY2 (by decide) c_134 c_137
private def t_139 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨57,29⟩ ⟨80,0⟩ ⟨25,-18⟩ 2)) (.splitX2 (.leaf ⟨65,35⟩ ⟨100,0⟩ ⟨41,-28⟩ 7) (.leaf ⟨50,27⟩ ⟨72,0⟩ ⟨26,-18⟩ 2))) (.splitY2 .skip (.leaf ⟨56,30⟩ ⟨70,0⟩ ⟨36,-23⟩ 4))) .skip))
private theorem c_139 : checkTwoVarTree true (884736) (475136) (32768) (16384) (491520) (950272) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨55,32⟩ ⟨120,0⟩ ⟨34,-21⟩ 2))) .skip) .skip) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨49,27⟩ ⟨84,0⟩ ⟨27,-18⟩ 4) (.leaf ⟨55,32⟩ ⟨112,0⟩ ⟨27,-17⟩ 3)) (.splitY2 (.leaf ⟨49,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨55,32⟩ ⟨66,0⟩ ⟨48,-29⟩ 4))) .skip))
private theorem c_140 : checkTwoVarTree true (884736) (507904) (32768) (16384) (491520) (950272) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (884736) (491520) (32768) (32768) (491520) (950272) (32768) (32768) t_141 = true := combine_splitY2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitX3 t_138 t_141
private theorem c_142 : checkTwoVarTree true (884736) (491520) (32768) (32768) (458752) (950272) (65536) (32768) t_142 = true := combine_splitX3 (by decide) c_138 c_141
private def t_143 : TwoVarTree := .skip
private theorem c_143 : checkTwoVarTree true (884736) (491520) (32768) (32768) (458752) (1015808) (65536) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY3 t_142 t_143
private theorem c_144 : checkTwoVarTree true (884736) (491520) (32768) (32768) (458752) (983040) (65536) (65536) t_144 = true := combine_splitY3 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitX2 t_131 t_144
private theorem c_145 : checkTwoVarTree true (851968) (491520) (65536) (32768) (458752) (983040) (65536) (65536) t_145 = true := combine_splitX2 (by decide) c_131 c_144
private def t_146 : TwoVarTree := .splitX3 t_130 t_145
private theorem c_146 : checkTwoVarTree true (851968) (491520) (65536) (32768) (393216) (983040) (131072) (65536) t_146 = true := combine_splitX3 (by decide) c_130 c_145
private def t_147 : TwoVarTree := .splitY3 t_99 t_146
private theorem c_147 : checkTwoVarTree true (851968) (491520) (65536) (32768) (393216) (917504) (131072) (131072) t_147 = true := combine_splitY3 (by decide) c_99 c_146
private def t_148 : TwoVarTree := .splitY2 t_50 t_147
private theorem c_148 : checkTwoVarTree true (851968) (458752) (65536) (65536) (393216) (917504) (131072) (131072) t_148 = true := combine_splitY2 (by decide) c_50 c_147

def s3_tree_178 : TwoVarTree := t_148
theorem s3_cert_178 : checkTwoVarTree true (851968) (458752) (65536) (65536) (393216) (917504) (131072) (131072) s3_tree_178 = true := c_148

end DualSmale
