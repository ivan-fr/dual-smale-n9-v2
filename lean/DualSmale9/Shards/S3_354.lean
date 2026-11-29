import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (294912) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_1 : checkTwoVarTree true (589824) (557056) (65536) (32768) (294912) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,-14⟩ 2) (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 3)) (.leaf ⟨35,49⟩ ⟨144,16⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨34,35⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨17,22⟩ ⟨76,0⟩ ⟨9,-5⟩ 5)) (.leaf ⟨35,43⟩ ⟨152,4⟩ ⟨0,0⟩ 2))))
private theorem c_2 : checkTwoVarTree true (589824) (622592) (65536) (32768) (294912) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (589824) (589824) (65536) (65536) (294912) (835584) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (589824) (589824) (65536) (65536) (294912) (819200) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_5 : checkTwoVarTree true (589824) (557056) (65536) (32768) (360448) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨14,-3⟩ ⟨0,0⟩ ⟨0,-7⟩ 2) (.splitY3 (.leaf ⟨15,47⟩ ⟨0,0⟩ ⟨32,0⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-56⟩ 2) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-28⟩ 1) (.leaf ⟨35,123⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX2 (.leaf ⟨31,51⟩ ⟨136,16⟩ ⟨0,0⟩ 3) (.leaf ⟨35,51⟩ ⟨130,16⟩ ⟨0,0⟩ 1))))
private theorem c_6 : checkTwoVarTree true (589824) (622592) (65536) (32768) (360448) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (589824) (65536) (65536) (360448) (802816) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (589824) (557056) (65536) (32768) (360448) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (557056) (622592) (32768) (32768) (360448) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-89⟩ 3) (.splitX2 .skip (.splitX3 (.leaf ⟨56,-2⟩ ⟨32,-43⟩ ⟨8,-43⟩ 3) (.leaf ⟨128,0⟩ ⟨19,-26⟩ ⟨26,-125⟩ 5)))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨35,54⟩ ⟨128,20⟩ ⟨40,-8⟩ 4))))
private theorem c_10 : checkTwoVarTree true (622592) (606208) (32768) (16384) (360448) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 4)) (.splitY3 (.leaf ⟨22,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨35,39⟩ ⟨128,-4⟩ ⟨14,-7⟩ 2) (.splitY2 (.leaf ⟨35,39⟩ ⟨128,-2⟩ ⟨18,-6⟩ 2) (.leaf ⟨35,44⟩ ⟨128,0⟩ ⟨32,-12⟩ 2))))
private theorem c_11 : checkTwoVarTree true (622592) (638976) (32768) (16384) (360448) (835584) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (622592) (622592) (32768) (32768) (360448) (835584) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (589824) (622592) (65536) (32768) (360448) (835584) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (589824) (589824) (65536) (65536) (360448) (835584) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (589824) (589824) (65536) (65536) (360448) (819200) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitX3 t_4 t_15
private theorem c_16 : checkTwoVarTree true (589824) (589824) (65536) (65536) (327680) (819200) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_4 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (589824) (557056) (65536) (32768) (294912) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (557056) (622592) (32768) (32768) (294912) (884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨36,41⟩ ⟨150,0⟩ ⟨15,-8⟩ 4)) .skip) (.splitX3 (.splitX2 (.leaf ⟨35,34⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨18,25⟩ ⟨86,10⟩ ⟨13,-5⟩ 5)) (.splitX2 .skip (.leaf ⟨20,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (622592) (606208) (32768) (16384) (294912) (868352) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨19,35⟩ ⟨148,36⟩ ⟨4,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨12,17⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨19,20⟩ ⟨112,-6⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨19,20⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (606208) (638976) (16384) (16384) (294912) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨20,35⟩ ⟨138,24⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨19,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨20,35⟩ ⟨136,24⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨5,6⟩ ⟨29,1⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨57,0⟩ ⟨0,0⟩ 2)))
private theorem c_21 : checkTwoVarTree true (638976) (638976) (16384) (16384) (294912) (868352) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (622592) (638976) (32768) (16384) (294912) (868352) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (622592) (622592) (32768) (32768) (294912) (868352) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,11⟩ ⟨73,0⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_24 : checkTwoVarTree true (622592) (622592) (32768) (32768) (294912) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (622592) (622592) (32768) (32768) (294912) (884736) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_18 t_25
private theorem c_26 : checkTwoVarTree true (589824) (622592) (65536) (32768) (294912) (884736) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitY2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (589824) (589824) (65536) (65536) (294912) (884736) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨20,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨19,20⟩ ⟨96,-2⟩ ⟨14,-6⟩ 4) (.leaf ⟨11,11⟩ ⟨52,-2⟩ ⟨7,-3⟩ 2))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨22,22⟩ ⟨108,0⟩ ⟨14,-5⟩ 3)))))) .skip)))
private theorem c_28 : checkTwoVarTree true (589824) (589824) (65536) (65536) (360448) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (589824) (589824) (65536) (65536) (327680) (884736) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_16 t_29
private theorem c_30 : checkTwoVarTree true (589824) (589824) (65536) (65536) (327680) (851968) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_16 c_29
private def t_31 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_31 : checkTwoVarTree true (688128) (557056) (32768) (32768) (294912) (819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-54⟩ 2) .skip)) (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 5))
private theorem c_32 : checkTwoVarTree true (688128) (540672) (32768) (16384) (360448) (819200) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-28⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-53⟩ 2) (.leaf ⟨31,26⟩ ⟨64,0⟩ ⟨0,0⟩ 7))) (.splitY3 (.leaf ⟨62,69⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.leaf ⟨37,48⟩ ⟨128,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨65,52⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_33 : checkTwoVarTree true (688128) (573440) (32768) (16384) (360448) (819200) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (688128) (557056) (32768) (32768) (360448) (819200) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (688128) (557056) (32768) (32768) (327680) (819200) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨100,0⟩ ⟨94,-95⟩ ⟨4,-32⟩ 4) .skip) .skip) (.splitY3 (.leaf ⟨39,38⟩ ⟨124,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨37,31⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨37,32⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨37,40⟩ ⟨128,2⟩ ⟨17,-8⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨39,43⟩ ⟨136,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨39,40⟩ ⟨126,0⟩ ⟨15,-9⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨11,12⟩ ⟨56,5⟩ ⟨0,0⟩ 2)) .skip)))))
private theorem c_36 : checkTwoVarTree true (688128) (557056) (32768) (32768) (294912) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨39,39⟩ ⟨120,0⟩ ⟨13,-8⟩ 2) .skip) (.splitX3 (.leaf ⟨39,40⟩ ⟨128,4⟩ ⟨17,-8⟩ 2) (.splitX2 .skip (.leaf ⟨39,40⟩ ⟨112,2⟩ ⟨31,-14⟩ 4)))))) .skip)
private theorem c_37 : checkTwoVarTree true (688128) (557056) (32768) (32768) (360448) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (688128) (557056) (32768) (32768) (327680) (884736) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (688128) (557056) (32768) (32768) (327680) (851968) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitX3 (.leaf ⟨104,91⟩ ⟨144,4⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨68,61⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.leaf ⟨112,-2⟩ ⟨103,-85⟩ ⟨0,0⟩ 1)))
private theorem c_40 : checkTwoVarTree true (753664) (540672) (32768) (16384) (327680) (819200) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨52,49⟩ ⟨116,0⟩ ⟨16,-10⟩ 4) (.splitX3 (.leaf ⟨41,29⟩ ⟨122,-12⟩ ⟨11,-10⟩ 5) .skip)) (.splitY3 (.leaf ⟨41,34⟩ ⟨112,-2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨23,25⟩ ⟨96,8⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨23,25⟩ ⟨96,8⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨71,57⟩ ⟨140,0⟩ ⟨12,-10⟩ 1) (.leaf ⟨12,11⟩ ⟨43,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨24,15⟩ ⟨76,-8⟩ ⟨0,0⟩ 3)))
private theorem c_41 : checkTwoVarTree true (753664) (540672) (32768) (16384) (294912) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨41,49⟩ ⟨128,24⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨41,45⟩ ⟨124,16⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨41,44⟩ ⟨128,14⟩ ⟨0,0⟩ 2) (.leaf ⟨41,46⟩ ⟨136,18⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_42 : checkTwoVarTree true (737280) (540672) (16384) (16384) (360448) (884736) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨42,33⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨43,33⟩ ⟨122,0⟩ ⟨16,-12⟩ 2)) .skip)) (.splitY3 (.leaf ⟨21,17⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨23,21⟩ ⟨72,2⟩ ⟨13,-8⟩ 5) (.leaf ⟨26,23⟩ ⟨76,0⟩ ⟨13,-8⟩ 3)) (.splitX2 .skip (.leaf ⟨24,19⟩ ⟨72,0⟩ ⟨13,-8⟩ 3)))))
private theorem c_43 : checkTwoVarTree true (770048) (540672) (16384) (16384) (360448) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (753664) (540672) (32768) (16384) (360448) (884736) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (753664) (540672) (32768) (16384) (327680) (884736) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY3 t_40 t_45
private theorem c_46 : checkTwoVarTree true (753664) (540672) (32768) (16384) (327680) (851968) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := (.splitX3 (.leaf ⟨112,0⟩ ⟨109,-92⟩ ⟨0,0⟩ 1) (.leaf ⟨69,44⟩ ⟨122,-16⟩ ⟨0,0⟩ 4))
private theorem c_47 : checkTwoVarTree true (753664) (573440) (32768) (16384) (327680) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨41,51⟩ ⟨144,26⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,21⟩ ⟨96,4⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨22,21⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨23,25⟩ ⟨84,8⟩ ⟨13,-9⟩ 3)))) (.splitY3 (.leaf ⟨41,36⟩ ⟨130,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,18⟩ ⟨92,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨23,22⟩ ⟨102,0⟩ ⟨0,0⟩ 2))))
private theorem c_48 : checkTwoVarTree true (737280) (573440) (16384) (16384) (294912) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.leaf ⟨24,21⟩ ⟨86,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,11⟩ ⟨46,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (770048) (573440) (16384) (16384) (294912) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (753664) (573440) (32768) (16384) (294912) (884736) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨41,27⟩ ⟨118,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨23,19⟩ ⟨80,0⟩ ⟨13,-8⟩ 5)) .skip)) (.splitY3 (.leaf ⟨41,40⟩ ⟨128,4⟩ ⟨13,-8⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨23,22⟩ ⟨86,0⟩ ⟨13,-8⟩ 3)) (.splitX2 .skip (.leaf ⟨25,20⟩ ⟨96,-2⟩ ⟨13,-7⟩ 3)))))
private theorem c_51 : checkTwoVarTree true (737280) (573440) (16384) (16384) (360448) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨42,35⟩ ⟨118,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨26,23⟩ ⟨84,0⟩ ⟨13,-8⟩ 3) (.splitX2 (.leaf ⟨26,21⟩ ⟨88,-2⟩ ⟨13,-8⟩ 2) (.leaf ⟨24,19⟩ ⟨76,0⟩ ⟨13,-8⟩ 2)))) (.splitY3 (.leaf ⟨47,41⟩ ⟨144,4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨26,21⟩ ⟨88,0⟩ ⟨13,-8⟩ 2) (.leaf ⟨26,19⟩ ⟨88,-4⟩ ⟨13,-8⟩ 4))))
private theorem c_52 : checkTwoVarTree true (770048) (573440) (16384) (16384) (360448) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (753664) (573440) (32768) (16384) (360448) (884736) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (753664) (573440) (32768) (16384) (327680) (884736) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY3 t_47 t_54
private theorem c_55 : checkTwoVarTree true (753664) (573440) (32768) (16384) (327680) (851968) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .splitY2 t_46 t_55
private theorem c_56 : checkTwoVarTree true (753664) (557056) (32768) (32768) (327680) (851968) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_46 c_55
private def t_57 : TwoVarTree := .splitX2 t_39 t_56
private theorem c_57 : checkTwoVarTree true (720896) (557056) (65536) (32768) (327680) (851968) (65536) (65536) t_57 = true := combine_splitX2 (by decide) c_39 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨80,0⟩ ⟨116,-119⟩ ⟨0,0⟩ 2) (.leaf ⟨49,50⟩ ⟨128,4⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨37,51⟩ ⟨136,16⟩ ⟨0,0⟩ 4) (.leaf ⟨37,42⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨39,39⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (688128) (606208) (32768) (16384) (327680) (819200) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨37,37⟩ ⟨136,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨37,41⟩ ⟨142,0⟩ ⟨17,-8⟩ 4)) .skip) (.splitY3 (.leaf ⟨21,35⟩ ⟨128,28⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨21,19⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_59 : checkTwoVarTree true (671744) (606208) (16384) (16384) (294912) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨27,40⟩ ⟨128,20⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,11⟩ ⟨56,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨11,13⟩ ⟨50,4⟩ ⟨8,-5⟩ 8)))) (.splitY3 (.leaf ⟨22,23⟩ ⟨96,8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨22,23⟩ ⟨120,2⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨21,23⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨22,23⟩ ⟨120,4⟩ ⟨0,0⟩ 2)))))
private theorem c_60 : checkTwoVarTree true (704512) (606208) (16384) (16384) (294912) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (688128) (606208) (32768) (16384) (294912) (884736) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨37,33⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨20,19⟩ ⟨76,-4⟩ ⟨14,-7⟩ 5) (.leaf ⟨23,21⟩ ⟨84,-4⟩ ⟨13,-7⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,13⟩ ⟨48,2⟩ ⟨9,-3⟩ 3)))) .skip)
private theorem c_62 : checkTwoVarTree true (671744) (606208) (16384) (16384) (360448) (884736) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨32,41⟩ ⟨124,16⟩ ⟨17,-7⟩ 2) (.leaf ⟨39,33⟩ ⟨112,-8⟩ ⟨28,-16⟩ 6)) .skip) (.splitY3 (.splitX3 (.leaf ⟨24,21⟩ ⟨80,0⟩ ⟨14,-7⟩ 2) (.leaf ⟨24,21⟩ ⟨80,-4⟩ ⟨14,-7⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨24,23⟩ ⟨112,-4⟩ ⟨13,-7⟩ 2)) .skip)))
private theorem c_63 : checkTwoVarTree true (704512) (606208) (16384) (16384) (360448) (884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (688128) (606208) (32768) (16384) (360448) (884736) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree true (688128) (606208) (32768) (16384) (327680) (884736) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY3 t_58 t_65
private theorem c_66 : checkTwoVarTree true (688128) (606208) (32768) (16384) (327680) (851968) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_58 c_65
private def t_67 : TwoVarTree := (.splitX3 (.leaf ⟨38,39⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨37,37⟩ ⟨132,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨39,39⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_67 : checkTwoVarTree true (688128) (638976) (32768) (16384) (327680) (819200) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,33⟩ ⟨126,16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨20,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨21,19⟩ ⟨124,-4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨21,21⟩ ⟨130,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨21,18⟩ ⟨100,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨21,20⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨5,5⟩ ⟨34,0⟩ ⟨0,0⟩ 2) (.leaf ⟨18,21⟩ ⟨106,4⟩ ⟨15,-7⟩ 3)))))
private theorem c_68 : checkTwoVarTree true (671744) (638976) (16384) (16384) (294912) (884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨22,23⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨22,19⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨24,23⟩ ⟨120,0⟩ ⟨13,-7⟩ 3))) (.leaf ⟨11,11⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_69 : checkTwoVarTree true (704512) (638976) (16384) (16384) (294912) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (688128) (638976) (32768) (16384) (294912) (884736) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨11,13⟩ ⟨48,0⟩ ⟨7,-3⟩ 2) (.splitX2 (.splitY3 (.leaf ⟨36,35⟩ ⟨128,-2⟩ ⟨30,-12⟩ 2) .skip) (.leaf ⟨12,11⟩ ⟨48,-2⟩ ⟨7,-3⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨12,15⟩ ⟨60,4⟩ ⟨7,-3⟩ 2) (.splitX2 (.leaf ⟨11,11⟩ ⟨50,-2⟩ ⟨7,-3⟩ 2) (.leaf ⟨23,24⟩ ⟨86,2⟩ ⟨29,-12⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨23,22⟩ ⟨136,0⟩ ⟨13,-6⟩ 2)) .skip)))
private theorem c_71 : checkTwoVarTree true (671744) (638976) (16384) (16384) (360448) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨22,23⟩ ⟨104,4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨21,23⟩ ⟨112,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨24,25⟩ ⟨124,2⟩ ⟨13,-7⟩ 2)) (.splitX2 .skip (.leaf ⟨24,21⟩ ⟨120,-4⟩ ⟨13,-6⟩ 2)))) (.splitY3 (.leaf ⟨11,10⟩ ⟨52,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨56,-2⟩ ⟨8,-4⟩ 3) (.splitX2 (.leaf ⟨12,11⟩ ⟨68,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨11,10⟩ ⟨56,0⟩ ⟨8,-4⟩ 2)))))
private theorem c_72 : checkTwoVarTree true (704512) (638976) (16384) (16384) (360448) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (688128) (638976) (32768) (16384) (360448) (884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (688128) (638976) (32768) (16384) (327680) (884736) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY3 t_67 t_74
private theorem c_75 : checkTwoVarTree true (688128) (638976) (32768) (16384) (327680) (851968) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_67 c_74
private def t_76 : TwoVarTree := .splitY2 t_66 t_75
private theorem c_76 : checkTwoVarTree true (688128) (622592) (32768) (32768) (327680) (851968) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_66 c_75
private def t_77 : TwoVarTree := (.splitX3 (.leaf ⟨112,0⟩ ⟨131,-110⟩ ⟨0,0⟩ 1) (.leaf ⟨100,-16⟩ ⟨110,-135⟩ ⟨0,0⟩ 2))
private theorem c_77 : checkTwoVarTree true (753664) (606208) (32768) (16384) (327680) (819200) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨41,41⟩ ⟨144,8⟩ ⟨0,0⟩ 1) (.leaf ⟨23,22⟩ ⟨110,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨23,23⟩ ⟨110,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨12,9⟩ ⟨47,-2⟩ ⟨0,0⟩ 2))
private theorem c_78 : checkTwoVarTree true (753664) (606208) (32768) (16384) (294912) (884736) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨23,22⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨23,22⟩ ⟨112,0⟩ ⟨0,0⟩ 5) (.splitX2 .skip (.leaf ⟨25,20⟩ ⟨100,-2⟩ ⟨13,-7⟩ 2)))) (.splitY3 (.leaf ⟨23,21⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨25,24⟩ ⟨112,2⟩ ⟨13,-7⟩ 2) (.splitX2 (.leaf ⟨25,21⟩ ⟨112,-4⟩ ⟨13,-7⟩ 2) (.leaf ⟨25,20⟩ ⟨104,-4⟩ ⟨13,-7⟩ 2)))))
private theorem c_79 : checkTwoVarTree true (737280) (606208) (16384) (16384) (360448) (884736) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,11⟩ ⟨40,2⟩ ⟨0,0⟩ 1) (.leaf ⟨12,11⟩ ⟨56,3⟩ ⟨0,0⟩ 4)) (.leaf ⟨24,19⟩ ⟨104,-4⟩ ⟨0,0⟩ 3))
private theorem c_80 : checkTwoVarTree true (770048) (606208) (16384) (16384) (360448) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (753664) (606208) (32768) (16384) (360448) (884736) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_78 t_81
private theorem c_82 : checkTwoVarTree true (753664) (606208) (32768) (16384) (327680) (884736) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree true (753664) (606208) (32768) (16384) (327680) (851968) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.leaf ⟨46,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_84 : checkTwoVarTree true (753664) (638976) (32768) (16384) (327680) (819200) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨23,23⟩ ⟨118,0⟩ ⟨0,0⟩ 2) (.leaf ⟨24,23⟩ ⟨112,4⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨23,23⟩ ⟨96,4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,21⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨24,21⟩ ⟨110,0⟩ ⟨14,-7⟩ 3))) (.splitY3 (.leaf ⟨23,20⟩ ⟨94,-4⟩ ⟨0,0⟩ 1) (.leaf ⟨23,20⟩ ⟨128,-4⟩ ⟨0,0⟩ 3))) (.leaf ⟨24,19⟩ ⟨112,0⟩ ⟨0,0⟩ 5)))
private theorem c_85 : checkTwoVarTree true (753664) (638976) (32768) (16384) (327680) (884736) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (753664) (638976) (32768) (16384) (327680) (851968) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (753664) (622592) (32768) (32768) (327680) (851968) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitX2 t_76 t_87
private theorem c_88 : checkTwoVarTree true (720896) (622592) (65536) (32768) (327680) (851968) (65536) (65536) t_88 = true := combine_splitX2 (by decide) c_76 c_87
private def t_89 : TwoVarTree := .splitY2 t_57 t_88
private theorem c_89 : checkTwoVarTree true (720896) (589824) (65536) (65536) (327680) (851968) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_57 c_88
private def t_90 : TwoVarTree := .splitX2 t_30 t_89
private theorem c_90 : checkTwoVarTree true (655360) (589824) (131072) (65536) (327680) (851968) (65536) (65536) t_90 = true := combine_splitX2 (by decide) c_30 c_89

def s3_tree_354 : TwoVarTree := t_90
theorem s3_cert_354 : checkTwoVarTree true (655360) (589824) (131072) (65536) (327680) (851968) (65536) (65536) s3_tree_354 = true := c_90

end DualSmale
