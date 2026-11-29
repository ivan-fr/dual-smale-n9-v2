import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨129,93⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨82,-53⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨3,-15⟩ ⟨0,0⟩ 2) (.leaf ⟨113,68⟩ ⟨12,-11⟩ ⟨136,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨8,-29⟩ ⟨0,0⟩ 3) (.leaf ⟨109,68⟩ ⟨0,0⟩ ⟨128,0⟩ 2)))))
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨49,-28⟩ 1) .skip)) (.splitX2 (.splitX3 (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨40,-23⟩ 2) (.leafQ3 3)) (.splitX3 (.leaf ⟨132,71⟩ ⟨0,0⟩ ⟨112,0⟩ 2) (.leaf ⟨125,65⟩ ⟨0,0⟩ ⟨124,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨40,24⟩ ⟨0,0⟩ ⟨63,0⟩ 2) .skip) (.splitX3 (.leaf ⟨20,13⟩ ⟨0,0⟩ ⟨28,1⟩ 3) (.leafQ3 4)))))
private theorem c_1 : checkTwoVarTree true (327680) (851968) (65536) (65536) (884736) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (851968) (65536) (65536) (851968) (425984) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-29⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨3,-7⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-17⟩ 6))
private theorem c_3 : checkTwoVarTree true (458752) (819200) (65536) (32768) (819200) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨5,-14⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨80,0⟩ ⟨9,-27⟩ ⟨0,0⟩ 5) (.leaf ⟨116,0⟩ ⟨18,-47⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨128,0⟩ ⟨22,-47⟩ ⟨0,0⟩ 3) (.leaf ⟨124,-24⟩ ⟨18,-61⟩ ⟨13,-12⟩ 5)))
private theorem c_4 : checkTwoVarTree true (458752) (884736) (65536) (32768) (819200) (425984) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (425984) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨104,-2⟩ ⟨0,0⟩ ⟨27,-15⟩ 1) .skip) (.splitX3 (.leaf ⟨88,0⟩ ⟨7,-13⟩ ⟨0,0⟩ 2) (.leaf ⟨106,-4⟩ ⟨0,0⟩ ⟨25,-15⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨124,-2⟩ ⟨6,-14⟩ ⟨49,-27⟩ 2) (.leaf ⟨133,69⟩ ⟨0,0⟩ ⟨112,0⟩ 3)) (.splitX3 (.leaf ⟨152,-16⟩ ⟨6,-14⟩ ⟨46,-29⟩ 2) (.leaf ⟨144,-4⟩ ⟨0,0⟩ ⟨79,-43⟩ 3))))
private theorem c_6 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (409600) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨69,37⟩ ⟨0,0⟩ ⟨48,0⟩ 2) .skip) (.splitX3 (.leaf ⟨114,0⟩ ⟨0,0⟩ ⟨46,-29⟩ 2) (.leaf ⟨155,80⟩ ⟨0,0⟩ ⟨112,0⟩ 5)))
private theorem c_7 : checkTwoVarTree true (458752) (819200) (65536) (32768) (884736) (442368) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨109,-73⟩ 3) (.leaf ⟨41,20⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitX3 (.leaf ⟨57,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY3 (.leaf ⟨131,68⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_8 : checkTwoVarTree true (458752) (884736) (65536) (32768) (884736) (442368) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (442368) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (425984) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (458752) (851968) (65536) (65536) (851968) (425984) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (425984) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨7,-27⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨144,6⟩ ⟨7,-48⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨64,0⟩ ⟨5,-23⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (409600) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨5,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨77,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨152,0⟩ ⟨15,-62⟩ ⟨72,-51⟩ 6) (.leaf ⟨77,40⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_14 : checkTwoVarTree true (327680) (950272) (65536) (32768) (819200) (442368) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-47⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨112,-12⟩ ⟨1,-46⟩ ⟨78,-64⟩ 5) (.leaf ⟨62,41⟩ ⟨23,-25⟩ ⟨124,0⟩ 7))) (.splitY2 (.splitX3 (.leaf ⟨140,0⟩ ⟨17,-77⟩ ⟨0,0⟩ 2) (.leaf ⟨144,-8⟩ ⟨9,-74⟩ ⟨70,-51⟩ 3)) .skip))
private theorem c_15 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (819200) (442368) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (442368) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (425984) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨80,37⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 4)) (.splitX3 (.leaf ⟨144,-16⟩ ⟨7,-31⟩ ⟨105,-73⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_18 : checkTwoVarTree true (327680) (950272) (65536) (32768) (884736) (409600) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 7) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.leaf ⟨120,61⟩ ⟨36,-41⟩ ⟨108,-2⟩ 3) (.leaf ⟨68,0⟩ ⟨7,-30⟩ ⟨58,-34⟩ 6)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_19 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (884736) (409600) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (409600) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨6,-32⟩ ⟨114,-75⟩ 3) (.leafQ3 4)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (327680) (950272) (65536) (32768) (884736) (442368) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_22 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (884736) (442368) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (442368) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (425984) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (327680) (983040) (65536) (65536) (851968) (425984) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨10,-47⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨76,-8⟩ ⟨7,-38⟩ ⟨0,0⟩ 3) (.leaf ⟨124,-12⟩ ⟨17,-74⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨22,-73⟩ ⟨0,0⟩ 8)) .skip)
private theorem c_26 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (425984) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨106,-71⟩ 3) (.splitY3 (.leaf ⟨144,-4⟩ ⟨13,-39⟩ ⟨74,-41⟩ 3) (.leaf ⟨41,19⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitX3 (.splitY2 (.leaf ⟨136,-40⟩ ⟨15,-70⟩ ⟨7,-6⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨16,-43⟩ ⟨0,0⟩ 4) (.leaf ⟨41,19⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))) .skip)
private theorem c_27 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (409600) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨10,5⟩ ⟨0,0⟩ ⟨16,0⟩ 3) (.leaf ⟨48,25⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitY3 (.leafQ3 6) (.leafQ3 3))) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨212,-24⟩ ⟨45,-120⟩ ⟨35,-21⟩ 5) .skip) (.splitY2 (.leaf ⟨80,41⟩ ⟨0,0⟩ ⟨128,0⟩ 2) .skip)) (.splitY3 (.splitY2 (.leaf ⟨63,30⟩ ⟨27,-20⟩ ⟨38,0⟩ 4) .skip) (.leaf ⟨49,25⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))) .skip)
private theorem c_28 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (442368) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (425984) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (458752) (983040) (65536) (65536) (851968) (425984) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (425984) (65536) (32768) t_31 = true := combine_splitX2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitY2 t_12 t_31
private theorem c_32 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (425984) (65536) (32768) t_32 = true := combine_splitY2 (by decide) c_12 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨110,81⟩ ⟨0,0⟩ ⟨132,0⟩ 1) .skip) (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨74,-55⟩ 1) .skip)) (.splitX2 (.splitX3 (.leaf ⟨74,51⟩ ⟨0,0⟩ ⟨130,0⟩ 2) (.leaf ⟨23,15⟩ ⟨0,0⟩ ⟨46,0⟩ 2)) (.splitX3 (.leaf ⟨110,73⟩ ⟨30,-21⟩ ⟨124,0⟩ 5) (.leaf ⟨77,43⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_33 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (475136) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨120,-16⟩ ⟨0,0⟩ ⟨115,-106⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨22,18⟩ ⟨0,0⟩ ⟨57,4⟩ 3) (.leafQ3 6)) (.splitX3 (.leaf ⟨11,8⟩ ⟨0,0⟩ ⟨24,0⟩ 4) (.splitY3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_34 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (507904) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (491520) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨24,13⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip))))
private theorem c_36 : checkTwoVarTree true (327680) (851968) (65536) (65536) (884736) (491520) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (327680) (851968) (65536) (65536) (851968) (491520) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨44,0⟩ ⟨0,0⟩ ⟨25,-18⟩ 1) (.leaf ⟨129,79⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitX3 (.leaf ⟨132,0⟩ ⟨26,-48⟩ ⟨13,-9⟩ 3) (.leaf ⟨133,87⟩ ⟨0,0⟩ ⟨112,0⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨114,77⟩ ⟨16,-9⟩ ⟨128,0⟩ 2) (.leaf ⟨77,51⟩ ⟨0,0⟩ ⟨118,0⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨13,-38⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨101,-78⟩ 6))))
private theorem c_38 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (475136) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨120,-16⟩ ⟨0,0⟩ ⟨101,-88⟩ 2) (.leaf ⟨77,54⟩ ⟨0,0⟩ ⟨124,4⟩ 3)) (.splitX3 (.leaf ⟨54,44⟩ ⟨0,0⟩ ⟨65,4⟩ 2) (.leaf ⟨77,46⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_39 : checkTwoVarTree true (458752) (819200) (65536) (32768) (819200) (507904) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨37,27⟩ ⟨0,0⟩ ⟨60,0⟩ 2) (.leaf ⟨74,55⟩ ⟨18,-9⟩ ⟨124,0⟩ 3)) (.splitY3 (.leaf ⟨77,46⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨23,16⟩ ⟨0,0⟩ ⟨52,0⟩ 3)))
private theorem c_40 : checkTwoVarTree true (425984) (884736) (32768) (32768) (819200) (507904) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨48,163⟩ ⟨128,24⟩ ⟨28,22⟩ 3) (.leaf ⟨140,-16⟩ ⟨47,-113⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 3) (.leaf ⟨126,-2⟩ ⟨63,-119⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨25,63⟩ ⟨64,0⟩ ⟨15,10⟩ 3) (.leaf ⟨23,49⟩ ⟨64,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨77,46⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨23,14⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))
private theorem c_41 : checkTwoVarTree true (491520) (884736) (32768) (32768) (819200) (507904) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (458752) (884736) (65536) (32768) (819200) (507904) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (507904) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (491520) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨112,-75⟩ 3) .skip) (.splitX3 (.leaf ⟨124,77⟩ ⟨0,0⟩ ⟨128,4⟩ 5) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_45 : checkTwoVarTree true (458752) (819200) (65536) (32768) (884736) (475136) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨84,47⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) (.leafQ3 4)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_46 : checkTwoVarTree true (425984) (884736) (32768) (32768) (884736) (475136) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨80,43⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨79,44⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_47 : checkTwoVarTree true (491520) (884736) (32768) (32768) (884736) (475136) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (458752) (884736) (65536) (32768) (884736) (475136) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (475136) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨95,66⟩ ⟨0,0⟩ ⟨128,8⟩ 4) (.leafQ3 4)) .skip))
private theorem c_50 : checkTwoVarTree true (458752) (819200) (65536) (32768) (884736) (507904) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨48,27⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨12,7⟩ ⟨0,0⟩ ⟨32,0⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_51 : checkTwoVarTree true (458752) (884736) (65536) (32768) (884736) (507904) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (507904) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (491520) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX3 t_44 t_53
private theorem c_54 : checkTwoVarTree true (458752) (851968) (65536) (65536) (851968) (491520) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_44 c_53
private def t_55 : TwoVarTree := .splitX2 t_37 t_54
private theorem c_55 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (491520) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_37 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨74,43⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨44,27⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨74,43⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨44,27⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitY3 (.leaf ⟨23,13⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨55,36⟩ ⟨11,-9⟩ ⟨124,0⟩ 4))))
private theorem c_56 : checkTwoVarTree true (327680) (950272) (65536) (32768) (819200) (475136) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨32,23⟩ ⟨13,-14⟩ ⟨22,0⟩ 3) .skip) (.splitY2 (.leafQ3 4) .skip)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3))) (.splitX3 (.splitY2 (.leaf ⟨26,159⟩ ⟨112,8⟩ ⟨68,77⟩ 4) .skip) (.splitY3 (.splitY2 (.leaf ⟨23,17⟩ ⟨13,-13⟩ ⟨38,4⟩ 3) .skip) (.splitY2 (.leafQ3 3) .skip))))
private theorem c_57 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (819200) (475136) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (475136) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨44,35⟩ ⟨15,-11⟩ ⟨104,0⟩ 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_59 : checkTwoVarTree true (294912) (950272) (32768) (32768) (819200) (507904) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨44,27⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 3) (.leafQ3 5))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (360448) (950272) (32768) (32768) (819200) (507904) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (327680) (950272) (65536) (32768) (819200) (507904) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨10,79⟩ ⟨64,2⟩ ⟨60,63⟩ 3) .skip) (.splitY2 (.leaf ⟨21,68⟩ ⟨64,-2⟩ ⟨96,78⟩ 5) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip))))
private theorem c_62 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (819200) (507904) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (507904) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_58 t_63
private theorem c_64 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (491520) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_58 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_65 : checkTwoVarTree true (327680) (950272) (65536) (32768) (884736) (475136) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_66 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (884736) (475136) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (475136) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_68 : checkTwoVarTree true (327680) (950272) (65536) (32768) (884736) (507904) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (884736) (507904) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (507904) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (491520) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (327680) (983040) (65536) (65536) (851968) (491520) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨130,83⟩ ⟨81,-65⟩ ⟨52,0⟩ 7) (.leaf ⟨144,-16⟩ ⟨23,-112⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨105,83⟩ ⟨65,-42⟩ ⟨84,8⟩ 7) (.leaf ⟨128,-18⟩ ⟨13,-88⟩ ⟨68,-57⟩ 3)) (.leaf ⟨23,13⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨48,143⟩ ⟨128,8⟩ ⟨54,41⟩ 4) (.leaf ⟨64,2⟩ ⟨27,-60⟩ ⟨0,0⟩ 3)) .skip)) .skip)
private theorem c_73 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (475136) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨132,-20⟩ ⟨22,-111⟩ ⟨41,-40⟩ 2)) (.leaf ⟨45,133⟩ ⟨128,-4⟩ ⟨77,53⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨128,-12⟩ ⟨28,-125⟩ ⟨79,-75⟩ 6)))
private theorem c_74 : checkTwoVarTree true (425984) (950272) (32768) (32768) (802816) (507904) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨46,27⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_75 : checkTwoVarTree true (425984) (950272) (32768) (32768) (835584) (507904) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (425984) (950272) (32768) (32768) (819200) (507904) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨35,111⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨112,-24⟩ ⟨25,-126⟩ ⟨11,-11⟩ 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip)))
private theorem c_77 : checkTwoVarTree true (491520) (950272) (32768) (32768) (819200) (507904) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (458752) (950272) (65536) (32768) (819200) (507904) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (819200) (507904) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (507904) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY3 t_73 t_80
private theorem c_81 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (491520) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_73 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨24,13⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_82 : checkTwoVarTree true (425984) (950272) (32768) (32768) (884736) (475136) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨80,43⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)))
private theorem c_83 : checkTwoVarTree true (491520) (950272) (32768) (32768) (884736) (475136) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (458752) (950272) (65536) (32768) (884736) (475136) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .skip
private theorem c_85 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (884736) (475136) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (475136) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨48,27⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))) .skip)
private theorem c_87 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (507904) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (491520) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX3 t_81 t_88
private theorem c_89 : checkTwoVarTree true (458752) (983040) (65536) (65536) (851968) (491520) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitX2 t_72 t_89
private theorem c_90 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (491520) (65536) (32768) t_90 = true := combine_splitX2 (by decide) c_72 c_89
private def t_91 : TwoVarTree := .splitY2 t_55 t_90
private theorem c_91 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (491520) (65536) (32768) t_91 = true := combine_splitY2 (by decide) c_55 c_90
private def t_92 : TwoVarTree := .splitY3 t_32 t_91
private theorem c_92 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (458752) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_32 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) .skip) .skip)
private theorem c_93 : checkTwoVarTree true (327680) (851968) (65536) (65536) (983040) (425984) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-23⟩ 7) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,-59⟩ 5) .skip) (.splitX3 (.leaf ⟨117,51⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))))) .skip)
private theorem c_94 : checkTwoVarTree true (458752) (851968) (65536) (65536) (983040) (425984) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (393216) (851968) (131072) (65536) (983040) (425984) (65536) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 2))))
private theorem c_96 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (409600) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_97 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (442368) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (425984) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .skip
private theorem c_99 : checkTwoVarTree true (327680) (983040) (65536) (65536) (1015808) (425984) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (327680) (983040) (65536) (65536) (983040) (425984) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_101 : checkTwoVarTree true (458752) (983040) (65536) (65536) (950272) (409600) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 5))) .skip)
private theorem c_102 : checkTwoVarTree true (458752) (983040) (65536) (65536) (950272) (442368) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (458752) (983040) (65536) (65536) (950272) (425984) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (458752) (983040) (65536) (65536) (1015808) (425984) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (458752) (983040) (65536) (65536) (983040) (425984) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX2 t_100 t_105
private theorem c_106 : checkTwoVarTree true (393216) (983040) (131072) (65536) (983040) (425984) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_100 c_105
private def t_107 : TwoVarTree := .splitY2 t_95 t_106
private theorem c_107 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (425984) (65536) (32768) t_107 = true := combine_splitY2 (by decide) c_95 c_106
private def t_108 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)))) .skip))
private theorem c_108 : checkTwoVarTree true (393216) (851968) (131072) (65536) (983040) (491520) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)))) .skip)
private theorem c_109 : checkTwoVarTree true (327680) (983040) (65536) (65536) (983040) (491520) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨51,26⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leaf ⟨13,7⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) .skip)) .skip)
private theorem c_110 : checkTwoVarTree true (458752) (983040) (65536) (65536) (983040) (491520) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (393216) (983040) (131072) (65536) (983040) (491520) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY2 t_108 t_111
private theorem c_112 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (491520) (65536) (32768) t_112 = true := combine_splitY2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := .splitY3 t_107 t_112
private theorem c_113 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (458752) (65536) (65536) t_113 = true := combine_splitY3 (by decide) c_107 c_112
private def t_114 : TwoVarTree := .splitX3 t_92 t_113
private theorem c_114 : checkTwoVarTree true (393216) (917504) (131072) (131072) (917504) (458752) (131072) (65536) t_114 = true := combine_splitX3 (by decide) c_92 c_113

def s3_tree_320 : TwoVarTree := t_114
theorem s3_cert_320 : checkTwoVarTree true (393216) (917504) (131072) (131072) (917504) (458752) (131072) (65536) s3_tree_320 = true := c_114

end DualSmale
