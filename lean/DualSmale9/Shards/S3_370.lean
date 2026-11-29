import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨37,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,4⟩ ⟨48,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,12⟩ ⟨176,0⟩ ⟨7,-3⟩ 3))
private theorem c_0 : checkTwoVarTree true (557056) (819200) (32768) (32768) (278528) (925696) (16384) (8192) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨46,0⟩ ⟨15,-5⟩ 3)) (.leaf ⟨9,13⟩ ⟨124,0⟩ ⟨55,-17⟩ 2)) (.splitY3 (.leaf ⟨10,17⟩ ⟨102,8⟩ ⟨107,-24⟩ 4) (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨78,0⟩ ⟨91,-27⟩ 3)))) (.leaf ⟨9,12⟩ ⟨144,0⟩ ⟨15,-5⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨11,-5⟩ 2)))
private theorem c_1 : checkTwoVarTree true (557056) (819200) (32768) (32768) (278528) (942080) (16384) (8192) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (557056) (819200) (32768) (32768) (278528) (933888) (16384) (16384) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨11,15⟩ ⟨68,0⟩ ⟨123,-35⟩ 7) (.leaf ⟨9,15⟩ ⟨44,0⟩ ⟨124,-33⟩ 5)) (.leaf ⟨9,12⟩ ⟨140,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (925696) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨14,0⟩ ⟨23,-7⟩ 4) (.leaf ⟨7,19⟩ ⟨105,34⟩ ⟨132,4⟩ 6)) (.splitY3 (.leaf ⟨4,17⟩ ⟨42,17⟩ ⟨136,16⟩ 4) .skip)) (.splitX3 (.leaf ⟨11,14⟩ ⟨88,0⟩ ⟨91,-29⟩ 5) (.leaf ⟨13,16⟩ ⟨84,0⟩ ⟨123,-37⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)))
private theorem c_4 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (942080) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (933888) (16384) (16384) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (557056) (819200) (32768) (32768) (294912) (933888) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨14,-6⟩ 3) (.leaf ⟨9,12⟩ ⟨144,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨5,6⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (622592) (819200) (32768) (32768) (294912) (933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (589824) (819200) (65536) (32768) (294912) (933888) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 1)) (.splitY3 (.leafQ3 4) (.leafQ3 8))) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2) .skip))
private theorem c_9 : checkTwoVarTree true (589824) (884736) (65536) (32768) (294912) (933888) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (589824) (851968) (65536) (65536) (294912) (933888) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-5⟩ 6) (.splitY3 (.leaf ⟨5,19⟩ ⟨114,37⟩ ⟨114,4⟩ 3) .skip)) .skip)) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨15,-5⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨9,12⟩ ⟨136,0⟩ ⟨30,-11⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨27,-9⟩ 6) .skip) (.splitY3 (.leaf ⟨9,12⟩ ⟨120,0⟩ ⟨54,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-11⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (557056) (802816) (32768) (16384) (278528) (966656) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨9,13⟩ ⟨112,0⟩ ⟨92,-28⟩ 3) (.leaf ⟨9,13⟩ ⟨76,0⟩ ⟨123,-36⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2))
private theorem c_12 : checkTwoVarTree true (557056) (835584) (32768) (16384) (278528) (958464) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨45,-14⟩ 6) (.splitY2 .skip (.leaf ⟨3,15⟩ ⟨113,40⟩ ⟨128,2⟩ 3))) (.splitY3 (.leaf ⟨9,13⟩ ⟨92,0⟩ ⟨123,-35⟩ 3) (.leaf ⟨11,13⟩ ⟨120,-8⟩ ⟨122,-43⟩ 4))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2) (.leaf ⟨9,12⟩ ⟨104,0⟩ ⟨91,-30⟩ 4)))
private theorem c_13 : checkTwoVarTree true (557056) (835584) (32768) (16384) (278528) (974848) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (557056) (835584) (32768) (16384) (278528) (966656) (16384) (16384) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (557056) (819200) (32768) (32768) (278528) (966656) (16384) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨106,0⟩ ⟨54,-17⟩ 3) (.splitY2 .skip (.leaf ⟨2,23⟩ ⟨108,57⟩ ⟨136,24⟩ 3))) (.splitY3 (.leaf ⟨5,17⟩ ⟨73,25⟩ ⟨112,2⟩ 4) (.leaf ⟨3,23⟩ ⟨106,48⟩ ⟨136,16⟩ 5)))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-4⟩ 2)))
private theorem c_16 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (958464) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) .skip) (.leafQ3 3)) (.splitX3 (.leaf ⟨5,23⟩ ⟨120,43⟩ ⟨176,8⟩ 4) (.leaf ⟨5,19⟩ ⟨77,28⟩ ⟨176,8⟩ 5))))
private theorem c_17 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (974848) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (966656) (16384) (16384) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (557056) (819200) (32768) (32768) (294912) (966656) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨30,-11⟩ 2) (.leaf ⟨1,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))
private theorem c_20 : checkTwoVarTree true (606208) (802816) (16384) (16384) (278528) (966656) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨27,-9⟩ 7) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-11⟩ 6)) (.splitX2 (.splitY3 (.leaf ⟨9,12⟩ ⟨96,0⟩ ⟨91,-30⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨27,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_21 : checkTwoVarTree true (606208) (802816) (16384) (16384) (311296) (966656) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (606208) (802816) (16384) (16384) (294912) (966656) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2))
private theorem c_23 : checkTwoVarTree true (638976) (802816) (16384) (16384) (294912) (966656) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (622592) (802816) (32768) (16384) (294912) (966656) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2))
private theorem c_25 : checkTwoVarTree true (622592) (835584) (32768) (16384) (294912) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (622592) (819200) (32768) (32768) (294912) (966656) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_19 t_26
private theorem c_27 : checkTwoVarTree true (589824) (819200) (65536) (32768) (294912) (966656) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 2)))
private theorem c_28 : checkTwoVarTree true (557056) (884736) (32768) (32768) (278528) (966656) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 6)) (.leafQ3 3)))
private theorem c_29 : checkTwoVarTree true (557056) (884736) (32768) (32768) (311296) (966656) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (557056) (884736) (32768) (32768) (294912) (966656) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2) .skip) .skip)
private theorem c_31 : checkTwoVarTree true (622592) (884736) (32768) (32768) (294912) (966656) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (589824) (884736) (65536) (32768) (294912) (966656) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (589824) (851968) (65536) (65536) (294912) (966656) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitY3 t_10 t_33
private theorem c_34 : checkTwoVarTree true (589824) (851968) (65536) (65536) (294912) (950272) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_10 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨4,10⟩ ⟨34,7⟩ ⟨64,-4⟩ 5)) (.leafQ3 3)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨5,24⟩ ⟨62,27⟩ ⟨176,24⟩ 6) (.leafQ3 3))) (.leafQ3 4)))
private theorem c_35 : checkTwoVarTree true (557056) (819200) (32768) (32768) (344064) (933888) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leafQ3 4) (.leafQ3 7))
private theorem c_36 : checkTwoVarTree true (557056) (819200) (32768) (32768) (376832) (933888) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (557056) (819200) (32768) (32768) (360448) (933888) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨13,-4⟩ 2) (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨8,-3⟩ 2)) (.leaf ⟨11,12⟩ ⟨184,-8⟩ ⟨9,-4⟩ 3)))
private theorem c_38 : checkTwoVarTree true (622592) (819200) (32768) (32768) (344064) (933888) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨9,12⟩ ⟨120,4⟩ ⟨0,0⟩ 1)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 7) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)))
private theorem c_39 : checkTwoVarTree true (622592) (819200) (32768) (32768) (376832) (933888) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (622592) (819200) (32768) (32768) (360448) (933888) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (589824) (819200) (65536) (32768) (360448) (933888) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) .skip))
private theorem c_42 : checkTwoVarTree true (589824) (884736) (65536) (32768) (360448) (933888) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (589824) (851968) (65536) (65536) (360448) (933888) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨13,18⟩ ⟨90,0⟩ ⟨155,-44⟩ 3) .skip) .skip)) (.leafQ3 6)) (.splitY2 .skip (.splitX2 .skip (.leafQ3 4)))) (.splitY3 (.splitY2 .skip (.leafQ3 2)) (.splitY2 .skip (.leafQ3 2))))
private theorem c_44 : checkTwoVarTree true (557056) (819200) (32768) (32768) (360448) (966656) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨6,21⟩ ⟨121,42⟩ ⟨160,4⟩ 6) (.leaf ⟨4,23⟩ ⟨65,28⟩ ⟨160,20⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_45 : checkTwoVarTree true (622592) (819200) (32768) (32768) (344064) (958464) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨12,14⟩ ⟨90,0⟩ ⟨107,-37⟩ 4) (.splitY2 .skip (.leaf ⟨12,15⟩ ⟨94,0⟩ ⟨122,-43⟩ 3))) (.splitY3 (.leaf ⟨5,18⟩ ⟨77,26⟩ ⟨148,4⟩ 4) .skip)) (.splitX3 (.splitY2 (.leaf ⟨10,12⟩ ⟨104,0⟩ ⟨54,-19⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨10,12⟩ ⟨76,0⟩ ⟨121,-41⟩ 4) (.leaf ⟨10,12⟩ ⟨112,0⟩ ⟨137,-49⟩ 4))))
private theorem c_46 : checkTwoVarTree true (622592) (802816) (32768) (16384) (344064) (974848) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨9,12⟩ ⟨80,0⟩ ⟨123,-36⟩ 7) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2))
private theorem c_47 : checkTwoVarTree true (622592) (835584) (32768) (16384) (344064) (974848) (16384) (8192) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (622592) (819200) (32768) (32768) (344064) (974848) (16384) (8192) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (622592) (819200) (32768) (32768) (344064) (966656) (16384) (16384) t_49 = true := combine_splitY3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨8,20⟩ ⟨97,30⟩ ⟨128,0⟩ 3) (.leafQ3 4))) (.leafQ3 5))
private theorem c_50 : checkTwoVarTree true (622592) (819200) (32768) (32768) (376832) (958464) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨10,12⟩ ⟨64,0⟩ ⟨138,-47⟩ 6) (.leaf ⟨4,13⟩ ⟨15,5⟩ ⟨136,2⟩ 4))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_51 : checkTwoVarTree true (622592) (819200) (32768) (32768) (376832) (974848) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (622592) (819200) (32768) (32768) (376832) (966656) (16384) (16384) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (622592) (819200) (32768) (32768) (360448) (966656) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX2 t_44 t_53
private theorem c_54 : checkTwoVarTree true (589824) (819200) (65536) (32768) (360448) (966656) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_44 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨3,-2⟩ 2) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨11,-4⟩ 3) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_55 : checkTwoVarTree true (589824) (884736) (65536) (32768) (360448) (966656) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (589824) (851968) (65536) (65536) (360448) (966656) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY3 t_43 t_56
private theorem c_57 : checkTwoVarTree true (589824) (851968) (65536) (65536) (360448) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_43 c_56
private def t_58 : TwoVarTree := .splitX3 t_34 t_57
private theorem c_58 : checkTwoVarTree true (589824) (851968) (65536) (65536) (327680) (950272) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_34 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨3,15⟩ ⟨117,42⟩ ⟨112,0⟩ 3)) .skip) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨27,-9⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨53,-18⟩ 4))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨61,-19⟩ 6) (.leaf ⟨9,12⟩ ⟨100,-4⟩ ⟨105,-36⟩ 4)) (.leaf ⟨9,12⟩ ⟨80,0⟩ ⟨131,-37⟩ 6)))) .skip))
private theorem c_59 : checkTwoVarTree true (557056) (819200) (32768) (32768) (294912) (999424) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-11⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 6))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨53,-19⟩ 7) .skip))))
private theorem c_60 : checkTwoVarTree true (606208) (802816) (16384) (16384) (294912) (999424) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨29,-12⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 5)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,12⟩ ⟨128,0⟩ ⟨53,-20⟩ 3)))
private theorem c_61 : checkTwoVarTree true (638976) (802816) (16384) (16384) (294912) (999424) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (802816) (32768) (16384) (294912) (999424) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-11⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨9,12⟩ ⟨104,0⟩ ⟨90,-31⟩ 4) (.leaf ⟨5,15⟩ ⟨116,37⟩ ⟨176,0⟩ 5)) (.splitX3 (.leaf ⟨9,12⟩ ⟨92,0⟩ ⟨105,-39⟩ 4) (.leaf ⟨5,19⟩ ⟨78,29⟩ ⟨172,8⟩ 4)))) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 2)))
private theorem c_63 : checkTwoVarTree true (622592) (835584) (32768) (16384) (294912) (999424) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (622592) (819200) (32768) (32768) (294912) (999424) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (589824) (819200) (65536) (32768) (294912) (999424) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,13⟩ ⟨136,0⟩ ⟨123,-36⟩ 6) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3))
private theorem c_66 : checkTwoVarTree true (557056) (884736) (32768) (32768) (278528) (991232) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,15⟩ ⟨105,49⟩ ⟨144,24⟩ 4) (.leafQ3 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨91,-30⟩ 3) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨122,-39⟩ 4))) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (557056) (884736) (32768) (32768) (278528) (1007616) (16384) (8192) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (557056) (884736) (32768) (32768) (278528) (999424) (16384) (16384) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨9,13⟩ ⟨92,0⟩ ⟨139,-40⟩ 3)) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (557056) (884736) (32768) (32768) (311296) (999424) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (557056) (884736) (32768) (32768) (294912) (999424) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2) .skip) .skip)
private theorem c_71 : checkTwoVarTree true (622592) (884736) (32768) (32768) (294912) (999424) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (589824) (884736) (65536) (32768) (294912) (999424) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_65 t_72
private theorem c_73 : checkTwoVarTree true (589824) (851968) (65536) (65536) (294912) (999424) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_65 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree true (589824) (851968) (65536) (65536) (294912) (1032192) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (589824) (851968) (65536) (65536) (294912) (1015808) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨11,13⟩ ⟨96,0⟩ ⟨89,-32⟩ 5) (.leaf ⟨5,18⟩ ⟨107,38⟩ ⟨164,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨123,-37⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2))) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨5,14⟩ ⟨57,15⟩ ⟨160,-8⟩ 4) .skip)) (.leaf ⟨9,12⟩ ⟨38,0⟩ ⟨187,-51⟩ 4)) .skip)))
private theorem c_76 : checkTwoVarTree true (589824) (819200) (65536) (32768) (360448) (999424) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 4) .skip) .skip) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_77 : checkTwoVarTree true (589824) (884736) (65536) (32768) (360448) (999424) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (589824) (851968) (65536) (65536) (360448) (999424) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (589824) (851968) (65536) (65536) (360448) (1032192) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (589824) (851968) (65536) (65536) (360448) (1015808) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_75 t_80
private theorem c_81 : checkTwoVarTree true (589824) (851968) (65536) (65536) (327680) (1015808) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitY3 t_58 t_81
private theorem c_82 : checkTwoVarTree true (589824) (851968) (65536) (65536) (327680) (983040) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_58 c_81
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)) (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 2) (.leaf ⟨10,12⟩ ⟨128,0⟩ ⟨15,-5⟩ 2))) (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_83 : checkTwoVarTree true (688128) (802816) (32768) (16384) (327680) (950272) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨10,12⟩ ⟨112,0⟩ ⟨53,-22⟩ 8)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2)) .skip) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 4))
private theorem c_84 : checkTwoVarTree true (688128) (802816) (32768) (16384) (294912) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨10,12⟩ ⟨96,0⟩ ⟨89,-34⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨121,-42⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨120,-45⟩ 3))) .skip)
private theorem c_85 : checkTwoVarTree true (688128) (802816) (32768) (16384) (360448) (1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (688128) (802816) (32768) (16384) (327680) (1015808) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY3 t_83 t_86
private theorem c_87 : checkTwoVarTree true (688128) (802816) (32768) (16384) (327680) (983040) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (688128) (835584) (32768) (16384) (327680) (983040) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (688128) (819200) (32768) (32768) (327680) (983040) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (753664) (819200) (32768) (32768) (327680) (983040) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (720896) (819200) (65536) (32768) (327680) (983040) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .skip
private theorem c_92 : checkTwoVarTree true (720896) (884736) (65536) (32768) (327680) (983040) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (720896) (851968) (65536) (65536) (327680) (983040) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_82 t_93
private theorem c_94 : checkTwoVarTree true (655360) (851968) (131072) (65536) (327680) (983040) (65536) (65536) t_94 = true := combine_splitX2 (by decide) c_82 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_95 : checkTwoVarTree true (589824) (819200) (65536) (32768) (425984) (933888) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_96 : checkTwoVarTree true (589824) (884736) (65536) (32768) (425984) (933888) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (589824) (851968) (65536) (65536) (425984) (933888) (32768) (16384) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 2)) (.splitY2 (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leafQ3 2))) (.leafQ3 4)))
private theorem c_98 : checkTwoVarTree true (589824) (819200) (65536) (32768) (425984) (966656) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_99 : checkTwoVarTree true (589824) (884736) (65536) (32768) (425984) (966656) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (589824) (851968) (65536) (65536) (425984) (966656) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (589824) (851968) (65536) (65536) (425984) (950272) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) .skip)))) .skip)
private theorem c_102 : checkTwoVarTree true (589824) (851968) (65536) (65536) (491520) (950272) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (589824) (851968) (65536) (65536) (458752) (950272) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨80,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) .skip)
private theorem c_104 : checkTwoVarTree true (720896) (819200) (65536) (32768) (425984) (933888) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨10,12⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨122,-39⟩ 4) .skip)) (.splitY3 (.leafQ3 5) .skip)) .skip)
private theorem c_105 : checkTwoVarTree true (720896) (819200) (65536) (32768) (425984) (966656) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (720896) (819200) (65536) (32768) (425984) (950272) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) .skip)) .skip) .skip)
private theorem c_107 : checkTwoVarTree true (720896) (819200) (65536) (32768) (491520) (950272) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (720896) (819200) (65536) (32768) (458752) (950272) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .skip
private theorem c_109 : checkTwoVarTree true (720896) (884736) (65536) (32768) (458752) (950272) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (720896) (851968) (65536) (65536) (458752) (950272) (65536) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_103 t_110
private theorem c_111 : checkTwoVarTree true (655360) (851968) (131072) (65536) (458752) (950272) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_103 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree true (655360) (851968) (131072) (65536) (458752) (1015808) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (655360) (851968) (131072) (65536) (458752) (983040) (65536) (65536) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX3 t_94 t_113
private theorem c_114 : checkTwoVarTree true (655360) (851968) (131072) (65536) (393216) (983040) (131072) (65536) t_114 = true := combine_splitX3 (by decide) c_94 c_113

def s3_tree_370 : TwoVarTree := t_114
theorem s3_cert_370 : checkTwoVarTree true (655360) (851968) (131072) (65536) (393216) (983040) (131072) (65536) s3_tree_370 = true := c_114

end DualSmale
