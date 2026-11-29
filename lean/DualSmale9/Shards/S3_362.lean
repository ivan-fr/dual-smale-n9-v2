import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨32,-2⟩ ⟨25,-20⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (819200) (540672) (32768) (16384) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨49,41⟩ ⟨146,8⟩ ⟨0,0⟩ 2) (.leaf ⟨51,37⟩ ⟨122,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨20,15⟩ ⟨42,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨44,33⟩ ⟨114,0⟩ ⟨14,-10⟩ 2) (.leaf ⟨37,39⟩ ⟨112,22⟩ ⟨21,-8⟩ 3))) (.splitY3 (.leaf ⟨22,17⟩ ⟨50,0⟩ ⟨0,0⟩ 1) (.leaf ⟨25,19⟩ ⟨88,2⟩ ⟨0,0⟩ 3))) (.leaf ⟨51,35⟩ ⟨138,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (819200) (540672) (32768) (16384) (327680) (884736) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (819200) (540672) (32768) (16384) (327680) (851968) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨75,56⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨25,21⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.leaf ⟨46,33⟩ ⟨124,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨25,21⟩ ⟨88,4⟩ ⟨0,0⟩ 3) (.leaf ⟨25,18⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨26,17⟩ ⟨76,-2⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (819200) (573440) (32768) (16384) (327680) (851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (819200) (557056) (32768) (32768) (327680) (851968) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨109,67⟩ ⟨84,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨18,11⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.leaf ⟨49,30⟩ ⟨100,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_5 : checkTwoVarTree true (884736) (557056) (32768) (32768) (327680) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (851968) (557056) (65536) (32768) (327680) (851968) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨91,69⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨103,79⟩ ⟨128,4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨44,0⟩ ⟨38,-29⟩ ⟨5,-10⟩ 1) (.leaf ⟨144,0⟩ ⟨56,-42⟩ ⟨67,-117⟩ 4))) (.splitY3 (.leaf ⟨128,-4⟩ ⟨106,-87⟩ ⟨0,0⟩ 1) (.leaf ⟨22,17⟩ ⟨46,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨77,61⟩ ⟨128,12⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (819200) (540672) (32768) (16384) (458752) (819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨44,33⟩ ⟨112,2⟩ ⟨0,0⟩ 3) (.leaf ⟨22,17⟩ ⟨60,2⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨43,36⟩ ⟨126,8⟩ ⟨15,-8⟩ 2)) (.splitX2 (.leaf ⟨40,37⟩ ⟨112,8⟩ ⟨32,-16⟩ 5) (.leaf ⟨27,18⟩ ⟨72,0⟩ ⟨13,-8⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨41,37⟩ ⟨108,10⟩ ⟨36,-16⟩ 3)))))
private theorem c_8 : checkTwoVarTree true (802816) (540672) (16384) (16384) (425984) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨70,47⟩ ⟨148,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨54,36⟩ ⟨136,0⟩ ⟨13,-8⟩ 2) (.splitX2 (.leaf ⟨52,38⟩ ⟨128,4⟩ ⟨27,-16⟩ 3) (.leaf ⟨54,34⟩ ⟨118,0⟩ ⟨27,-17⟩ 2)))) (.splitY3 (.leaf ⟨51,29⟩ ⟨108,-10⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨26,17⟩ ⟨78,0⟩ ⟨0,0⟩ 2) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_9 : checkTwoVarTree true (835584) (540672) (16384) (16384) (425984) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (819200) (540672) (32768) (16384) (425984) (884736) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨44,29⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨54,37⟩ ⟨96,0⟩ ⟨28,-15⟩ 2)) (.splitX2 (.leaf ⟨22,15⟩ ⟨36,0⟩ ⟨20,-10⟩ 3) (.leaf ⟨31,23⟩ ⟨64,2⟩ ⟨14,-7⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨56,95⟩ ⟨55,25⟩ ⟨128,-4⟩ 4) .skip) .skip)) .skip)
private theorem c_11 : checkTwoVarTree true (802816) (540672) (16384) (16384) (491520) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨51,37⟩ ⟨116,4⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨70,55⟩ ⟨104,8⟩ ⟨58,-25⟩ 4) (.leaf ⟨76,50⟩ ⟨104,0⟩ ⟨51,-26⟩ 2)) (.leaf ⟨23,15⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨54,34⟩ ⟨132,0⟩ ⟨27,-16⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨53,39⟩ ⟨124,4⟩ ⟨30,-15⟩ 2) .skip) (.leaf ⟨34,23⟩ ⟨72,0⟩ ⟨28,-16⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_12 : checkTwoVarTree true (835584) (540672) (16384) (16384) (491520) (884736) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (819200) (540672) (32768) (16384) (491520) (884736) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (819200) (540672) (32768) (16384) (458752) (884736) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (819200) (540672) (32768) (16384) (458752) (851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨75,54⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨65,50⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨30,24⟩ ⟨68,3⟩ ⟨0,0⟩ 3)) (.leaf ⟨54,31⟩ ⟨92,-8⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree true (819200) (573440) (32768) (16384) (458752) (819200) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨49,36⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨25,17⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨32,25⟩ ⟨72,2⟩ ⟨30,-15⟩ 2) .skip) (.leaf ⟨25,17⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨25,18⟩ ⟨72,-2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨25,20⟩ ⟨96,2⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨12,9⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨25,18⟩ ⟨94,-4⟩ ⟨0,0⟩ 2)))))
private theorem c_17 : checkTwoVarTree true (802816) (573440) (16384) (16384) (425984) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,9⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_18 : checkTwoVarTree true (835584) (573440) (16384) (16384) (425984) (884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (819200) (573440) (32768) (16384) (425984) (884736) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨68,49⟩ ⟨128,0⟩ ⟨51,-25⟩ 7) (.leaf ⟨25,20⟩ ⟨76,2⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨85,67⟩ ⟨120,0⟩ ⟨86,-37⟩ 2) (.splitX3 (.leaf ⟨76,63⟩ ⟨72,0⟩ ⟨127,-54⟩ 4) .skip)) (.splitY3 (.leaf ⟨11,8⟩ ⟨30,0⟩ ⟨0,0⟩ 2) (.leaf ⟨35,29⟩ ⟨62,0⟩ ⟨43,-19⟩ 7)))) (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨49,35⟩ ⟨88,-2⟩ ⟨57,-29⟩ 4) .skip)) (.splitX2 .skip (.leaf ⟨15,11⟩ ⟨44,0⟩ ⟨14,-7⟩ 3))) .skip))
private theorem c_20 : checkTwoVarTree true (802816) (573440) (16384) (16384) (491520) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨51,36⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.leaf ⟨51,36⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨25,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,18⟩ ⟨54,0⟩ ⟨28,-15⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨37,25⟩ ⟨54,0⟩ ⟨57,-29⟩ 4) (.leaf ⟨53,36⟩ ⟨102,0⟩ ⟨51,-25⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨17,12⟩ ⟨26,0⟩ ⟨25,-13⟩ 4)) .skip))))
private theorem c_21 : checkTwoVarTree true (835584) (565248) (16384) (8192) (491520) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨23,16⟩ ⟨66,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨25,18⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨52,37⟩ ⟨108,0⟩ ⟨67,-32⟩ 4) (.leaf ⟨53,36⟩ ⟨120,0⟩ ⟨51,-25⟩ 2))))
private theorem c_22 : checkTwoVarTree true (835584) (581632) (16384) (8192) (491520) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (835584) (573440) (16384) (16384) (491520) (884736) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (819200) (573440) (32768) (16384) (491520) (884736) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (819200) (573440) (32768) (16384) (458752) (884736) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_16 t_25
private theorem c_26 : checkTwoVarTree true (819200) (573440) (32768) (16384) (458752) (851968) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .splitY2 t_15 t_26
private theorem c_27 : checkTwoVarTree true (819200) (557056) (32768) (32768) (458752) (851968) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_15 c_26
private def t_28 : TwoVarTree := (.leaf ⟨81,49⟩ ⟨128,0⟩ ⟨0,0⟩ 6)
private theorem c_28 : checkTwoVarTree true (884736) (540672) (32768) (16384) (458752) (819200) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨53,32⟩ ⟨130,0⟩ ⟨0,0⟩ 4) (.leaf ⟨24,15⟩ ⟨62,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_29 : checkTwoVarTree true (884736) (540672) (32768) (16384) (425984) (884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨53,32⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨54,34⟩ ⟨118,0⟩ ⟨27,-16⟩ 2) (.leaf ⟨48,29⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨54,34⟩ ⟨86,0⟩ ⟨49,-27⟩ 3) (.leaf ⟨27,16⟩ ⟨36,0⟩ ⟨25,-14⟩ 5)))) (.splitY3 (.leaf ⟨24,15⟩ ⟨52,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨26,17⟩ ⟨76,0⟩ ⟨0,0⟩ 3) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_30 : checkTwoVarTree true (868352) (540672) (16384) (16384) (491520) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨49,29⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (901120) (540672) (16384) (16384) (491520) (884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (884736) (540672) (32768) (16384) (491520) (884736) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (884736) (540672) (32768) (16384) (458752) (884736) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitY3 t_28 t_33
private theorem c_34 : checkTwoVarTree true (884736) (540672) (32768) (16384) (458752) (851968) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨27,17⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨48,31⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,9⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))))
private theorem c_35 : checkTwoVarTree true (884736) (573440) (32768) (16384) (458752) (851968) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (884736) (557056) (32768) (32768) (458752) (851968) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_27 t_36
private theorem c_37 : checkTwoVarTree true (851968) (557056) (65536) (32768) (458752) (851968) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .splitX3 t_6 t_37
private theorem c_38 : checkTwoVarTree true (851968) (557056) (65536) (32768) (393216) (851968) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_6 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨33,24⟩ ⟨124,0⟩ ⟨12,-10⟩ 4) (.splitX2 (.leaf ⟨6,4⟩ ⟨27,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨25,20⟩ ⟨92,4⟩ ⟨12,-9⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨25,19⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨25,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨21,0⟩ ⟨0,0⟩ 5)) .skip)))
private theorem c_39 : checkTwoVarTree true (802816) (540672) (16384) (16384) (294912) (950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨13,9⟩ ⟨51,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,4⟩ ⟨39,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,4⟩ ⟨34,-1⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨10,8⟩ ⟨56,4⟩ ⟨6,-5⟩ 4)) (.leaf ⟨11,8⟩ ⟨56,4⟩ ⟨6,-5⟩ 3))))
private theorem c_40 : checkTwoVarTree true (835584) (532480) (16384) (8192) (294912) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨26,17⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,4⟩ ⟨37,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨3,2⟩ ⟨20,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,7⟩ ⟨54,0⟩ ⟨6,-5⟩ 3))))
private theorem c_41 : checkTwoVarTree true (835584) (548864) (16384) (8192) (294912) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (835584) (540672) (16384) (16384) (294912) (950272) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (819200) (540672) (32768) (16384) (294912) (950272) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨25,18⟩ ⟨90,0⟩ ⟨12,-9⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨24,19⟩ ⟨98,0⟩ ⟨13,-9⟩ 4) (.leaf ⟨25,19⟩ ⟨94,0⟩ ⟨13,-9⟩ 3)) (.splitX2 .skip (.leaf ⟨25,19⟩ ⟨98,0⟩ ⟨15,-9⟩ 7)))) .skip)
private theorem c_44 : checkTwoVarTree true (802816) (540672) (16384) (16384) (360448) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨27,19⟩ ⟨86,0⟩ ⟨12,-9⟩ 3) (.splitX2 (.leaf ⟨25,18⟩ ⟨88,0⟩ ⟨13,-9⟩ 3) (.leaf ⟨27,17⟩ ⟨88,0⟩ ⟨12,-9⟩ 2))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitY3 (.splitX3 (.leaf ⟨26,17⟩ ⟨106,0⟩ ⟨0,0⟩ 2) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨27,19⟩ ⟨128,0⟩ ⟨16,-11⟩ 3)))))
private theorem c_45 : checkTwoVarTree true (835584) (540672) (16384) (16384) (360448) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (819200) (540672) (32768) (16384) (360448) (950272) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (819200) (540672) (32768) (16384) (327680) (950272) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨26,0⟩ ⟨0,0⟩ 4)) .skip) .skip))) .skip)
private theorem c_48 : checkTwoVarTree true (819200) (540672) (32768) (16384) (327680) (1015808) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (819200) (540672) (32768) (16384) (327680) (983040) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨25,19⟩ ⟨122,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,5⟩ ⟨42,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨43,0⟩ ⟨0,0⟩ 5))))
private theorem c_50 : checkTwoVarTree true (802816) (565248) (16384) (8192) (294912) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨25,20⟩ ⟨126,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨22,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨42,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2))))
private theorem c_51 : checkTwoVarTree true (802816) (581632) (16384) (8192) (294912) (950272) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (802816) (573440) (16384) (16384) (294912) (950272) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨26,19⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,4⟩ ⟨37,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 4))
private theorem c_53 : checkTwoVarTree true (835584) (573440) (16384) (16384) (294912) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (819200) (573440) (32768) (16384) (294912) (950272) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨24,19⟩ ⟨102,0⟩ ⟨13,-9⟩ 3) (.leaf ⟨26,20⟩ ⟨104,0⟩ ⟨12,-9⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨24,21⟩ ⟨108,4⟩ ⟨16,-9⟩ 3)) (.leaf ⟨25,19⟩ ⟨104,0⟩ ⟨13,-8⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨26,21⟩ ⟨112,0⟩ ⟨13,-8⟩ 3) (.splitX2 (.leaf ⟨12,9⟩ ⟨52,0⟩ ⟨9,-5⟩ 4) (.leaf ⟨33,26⟩ ⟨128,0⟩ ⟨27,-17⟩ 5))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨16,13⟩ ⟨94,0⟩ ⟨13,-9⟩ 6))) .skip)))
private theorem c_55 : checkTwoVarTree true (802816) (573440) (16384) (16384) (360448) (950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨26,19⟩ ⟨120,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨17,13⟩ ⟨84,0⟩ ⟨12,-9⟩ 5)) (.splitX2 .skip (.leaf ⟨27,18⟩ ⟨136,0⟩ ⟨14,-9⟩ 2)))) (.splitY3 (.leaf ⟨13,9⟩ ⟨62,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨26,18⟩ ⟨132,0⟩ ⟨13,-8⟩ 2)))))
private theorem c_56 : checkTwoVarTree true (835584) (573440) (16384) (16384) (360448) (950272) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (819200) (573440) (32768) (16384) (360448) (950272) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (819200) (573440) (32768) (16384) (327680) (950272) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨25,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨15,11⟩ ⟨94,2⟩ ⟨12,-9⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) .skip))) (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,8⟩ ⟨66,0⟩ ⟨12,-9⟩ 6))) .skip) .skip)))
private theorem c_59 : checkTwoVarTree true (819200) (573440) (32768) (16384) (327680) (1015808) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (819200) (573440) (32768) (16384) (327680) (983040) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_49 t_60
private theorem c_61 : checkTwoVarTree true (819200) (557056) (32768) (32768) (327680) (983040) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_49 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,16⟩ ⟨86,0⟩ ⟨0,0⟩ 1) (.leaf ⟨13,8⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_62 : checkTwoVarTree true (884736) (540672) (32768) (16384) (294912) (950272) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,16⟩ ⟨94,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨27,17⟩ ⟨118,0⟩ ⟨12,-9⟩ 2) (.leaf ⟨27,16⟩ ⟨104,0⟩ ⟨12,-9⟩ 2)))) (.splitY3 (.leaf ⟨27,17⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_63 : checkTwoVarTree true (884736) (540672) (32768) (16384) (360448) (950272) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (884736) (540672) (32768) (16384) (327680) (950272) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨15,10⟩ ⟨70,0⟩ ⟨11,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 3)) .skip) .skip) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_65 : checkTwoVarTree true (884736) (540672) (32768) (16384) (327680) (1015808) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (884736) (540672) (32768) (16384) (327680) (983040) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨13,8⟩ ⟨72,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,17⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨68,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (884736) (573440) (32768) (16384) (327680) (950272) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨6,-5⟩ 3)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 5)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨12,-9⟩ 5)))
private theorem c_68 : checkTwoVarTree true (884736) (573440) (32768) (16384) (327680) (1015808) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (884736) (573440) (32768) (16384) (327680) (983040) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (884736) (557056) (32768) (32768) (327680) (983040) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_61 t_70
private theorem c_71 : checkTwoVarTree true (851968) (557056) (65536) (32768) (327680) (983040) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_61 c_70
private def t_72 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨44,0⟩ ⟨8,-5⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨33,25⟩ ⟨90,0⟩ ⟨27,-17⟩ 5) .skip) (.leaf ⟨27,19⟩ ⟨98,0⟩ ⟨13,-8⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_72 : checkTwoVarTree true (819200) (540672) (32768) (16384) (425984) (950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨26,20⟩ ⟨96,0⟩ ⟨13,-8⟩ 2) .skip)) (.splitX2 .skip (.splitY3 (.leaf ⟨26,19⟩ ⟨80,0⟩ ⟨27,-16⟩ 6) .skip))) .skip) .skip)
private theorem c_73 : checkTwoVarTree true (802816) (573440) (16384) (16384) (425984) (950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨26,18⟩ ⟨106,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨27,18⟩ ⟨102,0⟩ ⟨13,-8⟩ 2)) (.leaf ⟨25,18⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨25,17⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨26,18⟩ ⟨88,0⟩ ⟨27,-15⟩ 4) (.leaf ⟨26,18⟩ ⟨78,0⟩ ⟨27,-16⟩ 4)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_74 : checkTwoVarTree true (835584) (573440) (16384) (16384) (425984) (950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (819200) (573440) (32768) (16384) (425984) (950272) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (819200) (557056) (32768) (32768) (425984) (950272) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨27,18⟩ ⟨68,0⟩ ⟨31,-17⟩ 4)) (.splitX2 .skip (.leaf ⟨13,9⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) .skip) .skip)))
private theorem c_77 : checkTwoVarTree true (819200) (557056) (32768) (32768) (491520) (950272) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (819200) (557056) (32768) (32768) (458752) (950272) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (819200) (557056) (32768) (32768) (458752) (1015808) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (819200) (557056) (32768) (32768) (458752) (983040) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨35,21⟩ ⟨92,0⟩ ⟨26,-17⟩ 6) (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨27,17⟩ ⟨92,0⟩ ⟨16,-11⟩ 2)) (.splitX2 (.leaf ⟨27,17⟩ ⟨110,0⟩ ⟨12,-8⟩ 2) (.leaf ⟨31,21⟩ ⟨96,0⟩ ⟨26,-18⟩ 4))) (.splitY2 .skip (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_81 : checkTwoVarTree true (868352) (540672) (16384) (16384) (425984) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_82 : checkTwoVarTree true (901120) (540672) (16384) (16384) (425984) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (884736) (540672) (32768) (16384) (425984) (950272) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨26,17⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨56,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.leaf ⟨17,11⟩ ⟨60,0⟩ ⟨13,-9⟩ 2) (.leaf ⟨27,18⟩ ⟨96,0⟩ ⟨27,-17⟩ 4)) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))
private theorem c_84 : checkTwoVarTree true (884736) (573440) (32768) (16384) (425984) (950272) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (884736) (557056) (32768) (32768) (425984) (950272) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨26,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨54,34⟩ ⟨90,0⟩ ⟨57,-31⟩ 2) .skip))) .skip) (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨27,18⟩ ⟨64,0⟩ ⟨28,-16⟩ 4) (.splitY3 (.leaf ⟨19,13⟩ ⟨32,0⟩ ⟨25,-13⟩ 3) .skip)) .skip) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_86 : checkTwoVarTree true (884736) (557056) (32768) (32768) (491520) (950272) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (884736) (557056) (32768) (32768) (458752) (950272) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (884736) (557056) (32768) (32768) (458752) (1015808) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (884736) (557056) (32768) (32768) (458752) (983040) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_80 t_89
private theorem c_90 : checkTwoVarTree true (851968) (557056) (65536) (32768) (458752) (983040) (65536) (65536) t_90 = true := combine_splitX2 (by decide) c_80 c_89
private def t_91 : TwoVarTree := .splitX3 t_71 t_90
private theorem c_91 : checkTwoVarTree true (851968) (557056) (65536) (32768) (393216) (983040) (131072) (65536) t_91 = true := combine_splitX3 (by decide) c_71 c_90
private def t_92 : TwoVarTree := .splitY3 t_38 t_91
private theorem c_92 : checkTwoVarTree true (851968) (557056) (65536) (32768) (393216) (917504) (131072) (131072) t_92 = true := combine_splitY3 (by decide) c_38 c_91

def s3_tree_362 : TwoVarTree := t_92
theorem s3_cert_362 : checkTwoVarTree true (851968) (557056) (65536) (32768) (393216) (917504) (131072) (131072) s3_tree_362 = true := c_92

end DualSmale
