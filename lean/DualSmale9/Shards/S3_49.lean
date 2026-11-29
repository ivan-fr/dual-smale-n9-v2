import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 5)) (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 7) (.splitX3 .skip (.leafQ3 6)))))) .skip)
private theorem c_0 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨50,-23⟩ 6) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨178,133⟩ ⟨72,4⟩ 6)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨51,-25⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨187,131⟩ ⟨80,0⟩ 7) (.leaf ⟨0,0⟩ ⟨100,-8⟩ ⟨39,-25⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨11,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-13⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨11,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨12,-7⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-950272) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-983040) (294912) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨141,132⟩ ⟨80,2⟩ 3))) .skip) .skip))
private theorem c_4 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-1015808) (294912) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨23,-15⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨23,-16⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨140,12⟩ ⟨37,-28⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨11,-8⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨168,14⟩ ⟨39,-24⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-14⟩ 2)))) (.splitY3 (.splitX3 .skip (.leaf ⟨62,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨21,-15⟩ 4)))))
private theorem c_5 : checkTwoVarTree true (-688128) (671744) (32768) (16384) (-950272) (294912) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨29,-11⟩ ⟨4,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨21,-15⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨23,-15⟩ 4) (.leaf ⟨0,0⟩ ⟨40,-8⟩ ⟨5,-4⟩ 5)))
private theorem c_6 : checkTwoVarTree true (-704512) (704512) (16384) (16384) (-950272) (294912) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,6⟩ ⟨16,-15⟩ 3) .skip)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨11,-8⟩ 6)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨158,165⟩ ⟨72,2⟩ 3) .skip)) (.leaf ⟨0,0⟩ ⟨140,4⟩ ⟨23,-14⟩ 6)))
private theorem c_7 : checkTwoVarTree true (-671744) (704512) (16384) (16384) (-950272) (294912) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-688128) (704512) (32768) (16384) (-950272) (294912) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-983040) (294912) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitX2 t_3 t_10
private theorem c_11 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-983040) (294912) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨19,-15⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨8,-5⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4)))
private theorem c_12 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (294912) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨32,-31⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨164,-8⟩ ⟨35,-30⟩ 4))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨44,-53⟩ 4))) .skip)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨76,4⟩ ⟨18,-15⟩ 5) (.leaf ⟨0,0⟩ ⟨92,-8⟩ ⟨21,-16⟩ 4)) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨153,138⟩ ⟨80,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨32,-31⟩ 3))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨145,150⟩ ⟨72,0⟩ 5)))))
private theorem c_13 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-1015808) (294912) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨11,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨124,-8⟩ ⟨11,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨108,-6⟩ ⟨11,-8⟩ 4))
private theorem c_14 : checkTwoVarTree true (-704512) (737280) (16384) (16384) (-950272) (294912) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨73,8⟩ ⟨18,-14⟩ 5) (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨20,-17⟩ 3)) (.leaf ⟨0,0⟩ ⟨84,-16⟩ ⟨10,-9⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨152,-6⟩ ⟨32,-31⟩ 5) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-8⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨31,-12⟩ ⟨4,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨11,-8⟩ 2))))
private theorem c_15 : checkTwoVarTree true (-671744) (737280) (16384) (16384) (-950272) (294912) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-688128) (737280) (32768) (16384) (-950272) (294912) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨13,-8⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨20,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨21,-17⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨88,-16⟩ ⟨9,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨10,-9⟩ 3))))
private theorem c_17 : checkTwoVarTree true (-688128) (770048) (32768) (16384) (-950272) (294912) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-950272) (294912) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (294912) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-983040) (294912) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitY2 t_11 t_20
private theorem c_21 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-983040) (294912) (65536) (32768) t_21 = true := combine_splitY2 (by decide) c_11 c_20
private def t_22 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨64,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2))) .skip))
private theorem c_22 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-983040) (294912) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨28,-47⟩ 3) .skip))) .skip) .skip))
private theorem c_23 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-1015808) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,143⟩ ⟨80,0⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨132,165⟩ ⟨80,0⟩ 3) (.leaf ⟨0,0⟩ ⟨61,86⟩ ⟨48,0⟩ 5))) (.leaf ⟨66,-1⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨40,2⟩ ⟨11,-9⟩ 3) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨47,1⟩ ⟨10,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨20,-17⟩ 3))))
private theorem c_24 : checkTwoVarTree true (-638976) (737280) (16384) (16384) (-950272) (294912) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)))
private theorem c_25 : checkTwoVarTree true (-606208) (737280) (16384) (16384) (-950272) (294912) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-622592) (737280) (32768) (16384) (-950272) (294912) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨31,-32⟩ 2) (.leaf ⟨0,0⟩ ⟨112,169⟩ ⟨80,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨60,-9⟩ ⟨8,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨76,2⟩ ⟨10,-9⟩ 3)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨33,-30⟩ 2) (.leaf ⟨0,0⟩ ⟨110,4⟩ ⟨30,-29⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨31,-32⟩ 4)) (.leaf ⟨0,0⟩ ⟨82,2⟩ ⟨11,-8⟩ 3)))
private theorem c_27 : checkTwoVarTree true (-638976) (770048) (16384) (16384) (-950272) (294912) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨74,6⟩ ⟨21,-26⟩ 3) (.leaf ⟨0,0⟩ ⟨125,173⟩ ⟨96,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨47,-4⟩ ⟨8,-16⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨93,159⟩ ⟨80,0⟩ 4) (.leaf ⟨0,0⟩ ⟨152,6⟩ ⟨37,-55⟩ 4)))) (.splitY2 (.leaf ⟨65,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨19,-18⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-606208) (770048) (16384) (16384) (-950272) (278528) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨108,6⟩ ⟨27,-32⟩ 4) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-33⟩ 5) (.leaf ⟨0,0⟩ ⟨104,14⟩ ⟨20,-17⟩ 3)))
private theorem c_29 : checkTwoVarTree true (-606208) (770048) (16384) (16384) (-950272) (311296) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-606208) (770048) (16384) (16384) (-950272) (294912) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (-622592) (770048) (32768) (16384) (-950272) (294912) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-950272) (294912) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitX3 t_23 t_32
private theorem c_33 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-983040) (294912) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_23 c_32
private def t_34 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨65,1⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 3))))
private theorem c_34 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-983040) (294912) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-983040) (294912) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_22 t_35
private theorem c_36 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (294912) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_22 c_35
private def t_37 : TwoVarTree := .splitX2 t_21 t_36
private theorem c_37 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-983040) (294912) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_21 c_36
private def t_38 : TwoVarTree := .splitY2 t_0 t_37
private theorem c_38 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (294912) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_0 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)))) .skip)
private theorem c_39 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (360448) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨109,45⟩ ⟨144,-6⟩ 2) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨83,-41⟩ 3))) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3))) (.leafQ3 6)))
private theorem c_40 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-983040) (360448) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨26,-9⟩ ⟨4,-4⟩ 5) .skip)) (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,-4⟩ ⟨23,-13⟩ 5)))) (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_41 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-983040) (360448) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-983040) (360448) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨117,-52⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨50,-25⟩ 2) (.leaf ⟨0,0⟩ ⟨104,45⟩ ⟨128,-8⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨51,-26⟩ 4)) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨5,-3⟩ 3)))
private theorem c_43 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (360448) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨85,54⟩ ⟨48,0⟩ 3) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨46,0⟩ ⟨20,-13⟩ 6) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨36,-27⟩ 3)) .skip)))
private theorem c_44 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-1015808) (360448) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨41,-4⟩ ⟨8,-8⟩ 6) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨11,-7⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨7,-3⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨104,2⟩ ⟨21,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨35,-11⟩ ⟨4,-4⟩ 7))))
private theorem c_45 : checkTwoVarTree true (-688128) (737280) (32768) (16384) (-950272) (360448) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨12,-7⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨11,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨16,-5⟩ ⟨2,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨11,-8⟩ 5)))
private theorem c_46 : checkTwoVarTree true (-688128) (770048) (32768) (16384) (-950272) (360448) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-950272) (360448) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (360448) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-983040) (360448) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY2 t_42 t_49
private theorem c_50 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-983040) (360448) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_42 c_49
private def t_51 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨57,-26⟩ ⟨8,-16⟩ 4)) .skip)) .skip)) .skip) .skip))
private theorem c_51 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-983040) (360448) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-1015808) (360448) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨48,-7⟩ ⟨8,-10⟩ 5) (.leaf ⟨0,0⟩ ⟨56,5⟩ ⟨10,-8⟩ 3))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,10⟩ ⟨22,-15⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨128,10⟩ ⟨21,-14⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨148,2⟩ ⟨33,-36⟩ 3) .skip))) .skip))
private theorem c_53 : checkTwoVarTree true (-622592) (737280) (32768) (16384) (-950272) (360448) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨34,-31⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨56,-17⟩ ⟨8,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨88,-8⟩ ⟨10,-9⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨162,2⟩ ⟨21,-16⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,18⟩ ⟨35,-28⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨11,-7⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-638976) (770048) (16384) (16384) (-950272) (360448) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-31⟩ 7) (.leaf ⟨0,0⟩ ⟨53,8⟩ ⟨10,-8⟩ 4))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨33,-10⟩ ⟨4,-8⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨18,-17⟩ 6))))
private theorem c_55 : checkTwoVarTree true (-606208) (770048) (16384) (16384) (-950272) (360448) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-622592) (770048) (32768) (16384) (-950272) (360448) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-950272) (360448) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitX3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-983040) (360448) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨26,-33⟩ 4) .skip)) .skip))) .skip))
private theorem c_59 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-983040) (360448) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-983040) (360448) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_51 t_60
private theorem c_61 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (360448) (65536) (32768) t_61 = true := combine_splitY2 (by decide) c_51 c_60
private def t_62 : TwoVarTree := .splitX2 t_50 t_61
private theorem c_62 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-983040) (360448) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_50 c_61
private def t_63 : TwoVarTree := .splitY2 t_39 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (360448) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_39 c_62
private def t_64 : TwoVarTree := .splitY3 t_38 t_63
private theorem c_64 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (327680) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_38 c_63
private def t_65 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_65 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (294912) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_66 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-851968) (360448) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_67 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-851968) (360448) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 2) (.leaf ⟨62,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_68 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-851968) (360448) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-851968) (360448) (65536) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨2,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_70 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-851968) (360448) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-851968) (360448) (65536) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨11,-6⟩ 4) (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨11,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4))) (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_72 : checkTwoVarTree true (-622592) (688128) (32768) (32768) (-851968) (360448) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 8)
private theorem c_73 : checkTwoVarTree true (-557056) (688128) (32768) (32768) (-851968) (360448) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-851968) (360448) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_75 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-851968) (360448) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_76 : checkTwoVarTree true (-557056) (737280) (32768) (16384) (-851968) (360448) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨21,-15⟩ 3) (.leaf ⟨0,0⟩ ⟨96,10⟩ ⟨20,-15⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨11,-8⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,10⟩ ⟨19,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,0⟩ ⟨56,-3⟩ ⟨8,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_77 : checkTwoVarTree true (-573440) (770048) (16384) (16384) (-884736) (360448) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 4)
private theorem c_78 : checkTwoVarTree true (-540672) (770048) (16384) (16384) (-884736) (360448) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-557056) (770048) (32768) (16384) (-884736) (360448) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_80 : checkTwoVarTree true (-557056) (770048) (32768) (16384) (-819200) (360448) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-557056) (770048) (32768) (16384) (-851968) (360448) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_76 t_81
private theorem c_82 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-851968) (360448) (65536) (32768) t_82 = true := combine_splitY2 (by decide) c_76 c_81
private def t_83 : TwoVarTree := .splitX2 t_75 t_82
private theorem c_83 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-851968) (360448) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .splitY2 t_74 t_83
private theorem c_84 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-851968) (360448) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_74 c_83
private def t_85 : TwoVarTree := .splitX2 t_71 t_84
private theorem c_85 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-851968) (360448) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_71 c_84
private def t_86 : TwoVarTree := .splitY2 t_66 t_85
private theorem c_86 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (360448) (65536) (32768) t_86 = true := combine_splitY2 (by decide) c_66 c_85
private def t_87 : TwoVarTree := .splitY3 t_65 t_86
private theorem c_87 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (327680) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_65 c_86
private def t_88 : TwoVarTree := .splitX3 t_64 t_87
private theorem c_88 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (327680) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_64 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.leafQ3 4))) .skip)
private theorem c_89 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (425984) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-1015808) (425984) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 3)))
private theorem c_91 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-950272) (409600) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨26,-11⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-13⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-14⟩ 3))))
private theorem c_92 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-950272) (409600) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-950272) (409600) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.splitY2 (.leafQ3 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨88,-37⟩ 3) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨51,-23⟩ 3)))))
private theorem c_94 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-950272) (442368) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-950272) (425984) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX3 t_90 t_95
private theorem c_96 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-983040) (425984) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨22,-13⟩ 4)) .skip)) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,-16⟩ ⟨8,-7⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-2⟩ ⟨21,-13⟩ 6) (.leaf ⟨0,0⟩ ⟨122,8⟩ ⟨28,-13⟩ 3))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨29,-2⟩ ⟨4,-4⟩ 3) .skip))) .skip)))) .skip))
private theorem c_97 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (425984) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-983040) (425984) (65536) (32768) t_98 = true := combine_splitX2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY2 t_89 t_98
private theorem c_99 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (425984) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_89 c_98
private def t_100 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 2)))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))))) .skip))
private theorem c_100 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (491520) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (458752) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))
private theorem c_102 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-851968) (425984) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨5,-3⟩ 2))))
private theorem c_103 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-884736) (409600) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 5) (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨10,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3))))
private theorem c_104 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-884736) (442368) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-884736) (425984) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leafQ3 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2))))
private theorem c_106 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-819200) (425984) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-851968) (425984) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 3) .skip)) .skip) (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨29,-12⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_108 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-884736) (409600) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨20,-3⟩ ⟨2,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨14,-7⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨11,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3))))
private theorem c_109 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-884736) (409600) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨126,8⟩ ⟨11,-7⟩ 4))) .skip) (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨19,-18⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨11,-7⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨132,16⟩ ⟨21,-15⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_110 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-884736) (409600) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-884736) (409600) (32768) (16384) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY2 t_108 t_111
private theorem c_112 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (409600) (32768) (16384) t_112 = true := combine_splitY2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip)
private theorem c_113 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-884736) (442368) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨7,-3⟩ 2)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-7⟩ 3))))
private theorem c_114 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-884736) (442368) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨50,-15⟩ ⟨4,-6⟩ 3) .skip)) .skip)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-6⟩ 6)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨152,4⟩ ⟨14,-7⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨104,6⟩ ⟨10,-7⟩ 2) (.leaf ⟨0,0⟩ ⟨32,-1⟩ ⟨4,-4⟩ 3))))))
private theorem c_115 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-884736) (442368) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-884736) (442368) (32768) (16384) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (442368) (32768) (16384) t_117 = true := combine_splitY2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .splitY3 t_112 t_117
private theorem c_118 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (425984) (32768) (32768) t_118 = true := combine_splitY3 (by decide) c_112 c_117
private def t_119 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_119 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-819200) (425984) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-851968) (425984) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_107 t_120
private theorem c_121 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-851968) (425984) (65536) (32768) t_121 = true := combine_splitX2 (by decide) c_107 c_120
private def t_122 : TwoVarTree := .splitY2 t_102 t_121
private theorem c_122 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (425984) (65536) (32768) t_122 = true := combine_splitY2 (by decide) c_102 c_121
private def t_123 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) .skip)))
private theorem c_123 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-851968) (491520) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_124 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-884736) (491520) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2)))) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_125 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-819200) (491520) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-851968) (491520) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 7) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 6)) (.leafQ3 4)) (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨7,-3⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 5) .skip)))))
private theorem c_127 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (475136) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_128 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (507904) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (491520) (32768) (32768) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_130 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-819200) (475136) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)))
private theorem c_131 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-819200) (475136) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨214,-32⟩ ⟨7,-6⟩ 6) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨14,-7⟩ 3))))
private theorem c_132 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-819200) (475136) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-819200) (475136) (32768) (16384) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY2 t_130 t_133
private theorem c_134 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-819200) (475136) (32768) (16384) t_134 = true := combine_splitY2 (by decide) c_130 c_133
private def t_135 : TwoVarTree := (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 3)))
private theorem c_135 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-819200) (507904) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 3))
private theorem c_136 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-819200) (507904) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨7,-3⟩ 4))) (.splitY2 .skip (.leafQ3 7))) (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 2))))
private theorem c_137 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-819200) (507904) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-819200) (507904) (32768) (16384) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitY2 t_135 t_138
private theorem c_139 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-819200) (507904) (32768) (16384) t_139 = true := combine_splitY2 (by decide) c_135 c_138
private def t_140 : TwoVarTree := .splitY3 t_134 t_139
private theorem c_140 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-819200) (491520) (32768) (32768) t_140 = true := combine_splitY3 (by decide) c_134 c_139
private def t_141 : TwoVarTree := .splitX3 t_129 t_140
private theorem c_141 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-851968) (491520) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_129 c_140
private def t_142 : TwoVarTree := .splitX2 t_126 t_141
private theorem c_142 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-851968) (491520) (65536) (32768) t_142 = true := combine_splitX2 (by decide) c_126 c_141
private def t_143 : TwoVarTree := .splitY2 t_123 t_142
private theorem c_143 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (491520) (65536) (32768) t_143 = true := combine_splitY2 (by decide) c_123 c_142
private def t_144 : TwoVarTree := .splitY3 t_122 t_143
private theorem c_144 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (458752) (65536) (65536) t_144 = true := combine_splitY3 (by decide) c_122 c_143
private def t_145 : TwoVarTree := .splitX3 t_101 t_144
private theorem c_145 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (458752) (131072) (65536) t_145 = true := combine_splitX3 (by decide) c_101 c_144
private def t_146 : TwoVarTree := .splitY3 t_88 t_145
private theorem c_146 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (393216) (131072) (131072) t_146 = true := combine_splitY3 (by decide) c_88 c_145
private def t_147 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_147 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-655360) (393216) (131072) (131072) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitX3 t_146 t_147
private theorem c_148 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-786432) (393216) (262144) (131072) t_148 = true := combine_splitX3 (by decide) c_146 c_147

def s3_tree_49 : TwoVarTree := t_148
theorem s3_cert_49 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-786432) (393216) (262144) (131072) s3_tree_49 = true := c_148

end DualSmale
