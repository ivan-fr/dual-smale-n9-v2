import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (458752) (884736) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (688128) (557056) (32768) (32768) (425984) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨50,-8⟩ ⟨43,-51⟩ ⟨4,-28⟩ 5) (.splitX2 .skip (.leaf ⟨53,44⟩ ⟨108,4⟩ ⟨31,-15⟩ 2))) (.splitX3 (.leaf ⟨52,43⟩ ⟨128,0⟩ ⟨13,-7⟩ 2) (.splitX2 .skip (.leaf ⟨52,41⟩ ⟨112,0⟩ ⟨28,-15⟩ 2)))))
private theorem c_2 : checkTwoVarTree true (753664) (540672) (32768) (16384) (425984) (868352) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨41,31⟩ ⟨108,-8⟩ ⟨13,-8⟩ 2)) (.leaf ⟨41,40⟩ ⟨128,8⟩ ⟨21,-8⟩ 7)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨35,39⟩ ⟨92,12⟩ ⟨44,-13⟩ 4)))) (.splitX3 (.leaf ⟨51,42⟩ ⟨120,2⟩ ⟨28,-15⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨29,26⟩ ⟨76,4⟩ ⟨18,-7⟩ 2) (.leaf ⟨30,22⟩ ⟨72,0⟩ ⟨14,-7⟩ 2)) (.leaf ⟨15,13⟩ ⟨32,0⟩ ⟨14,-7⟩ 3))))
private theorem c_3 : checkTwoVarTree true (753664) (573440) (32768) (16384) (425984) (868352) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (753664) (557056) (32768) (32768) (425984) (868352) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨40,33⟩ ⟨124,0⟩ ⟨28,-16⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨39,38⟩ ⟨120,4⟩ ⟨32,-15⟩ 2) .skip) (.leaf ⟨26,23⟩ ⟨96,4⟩ ⟨13,-7⟩ 2))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨14,11⟩ ⟨32,0⟩ ⟨17,-9⟩ 4) .skip))))))
private theorem c_5 : checkTwoVarTree true (753664) (557056) (32768) (32768) (425984) (901120) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (753664) (557056) (32768) (32768) (425984) (884736) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (720896) (557056) (65536) (32768) (425984) (884736) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨41,44⟩ ⟨136,8⟩ ⟨36,-13⟩ 3)) (.splitX2 (.leaf ⟨37,43⟩ ⟨136,16⟩ ⟨45,-13⟩ 3) (.leaf ⟨40,45⟩ ⟨144,4⟩ ⟨31,-13⟩ 2)))) (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨7,32⟩ ⟨34,24⟩ ⟨48,12⟩ 4) .skip)))))
private theorem c_8 : checkTwoVarTree true (688128) (606208) (32768) (16384) (425984) (868352) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨35,78⟩ ⟨125,49⟩ ⟨130,0⟩ 7) .skip)) (.splitX2 (.splitY3 (.leaf ⟨18,18⟩ ⟨54,-2⟩ ⟨30,-11⟩ 2) .skip) (.leaf ⟨21,20⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip) (.splitX3 (.splitY2 (.leaf ⟨24,25⟩ ⟨80,0⟩ ⟨29,-12⟩ 3) (.leaf ⟨13,14⟩ ⟨48,0⟩ ⟨15,-6⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨46,45⟩ ⟨88,0⟩ ⟨93,-39⟩ 3) .skip) (.splitY3 (.leaf ⟨47,51⟩ ⟨120,4⟩ ⟨89,-33⟩ 2) (.leaf ⟨12,11⟩ ⟨31,0⟩ ⟨26,-10⟩ 4)))))
private theorem c_9 : checkTwoVarTree true (688128) (638976) (32768) (16384) (425984) (868352) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (688128) (622592) (32768) (32768) (425984) (868352) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨11,10⟩ ⟨40,0⟩ ⟨18,-8⟩ 3) .skip))))) .skip)
private theorem c_11 : checkTwoVarTree true (688128) (622592) (32768) (32768) (425984) (901120) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (688128) (622592) (32768) (32768) (425984) (884736) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨14,13⟩ ⟨36,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨41,37⟩ ⟨128,0⟩ ⟨27,-13⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨41,36⟩ ⟨128,-4⟩ ⟨28,-12⟩ 3) (.leaf ⟨34,44⟩ ⟨96,18⟩ ⟨53,-13⟩ 3)) (.splitX2 (.leaf ⟨38,35⟩ ⟨92,0⟩ ⟨59,-25⟩ 5) (.leaf ⟨50,49⟩ ⟨144,4⟩ ⟨52,-23⟩ 2)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨14,12⟩ ⟨54,0⟩ ⟨14,-7⟩ 3))) .skip))
private theorem c_13 : checkTwoVarTree true (737280) (606208) (16384) (16384) (425984) (884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨12,11⟩ ⟨44,2⟩ ⟨0,0⟩ 3) (.leaf ⟨24,19⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨23,18⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨52,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨24,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 .skip (.leaf ⟨15,13⟩ ⟨50,2⟩ ⟨16,-7⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨23,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨15,12⟩ ⟨54,0⟩ ⟨14,-7⟩ 2)))))
private theorem c_14 : checkTwoVarTree true (770048) (606208) (16384) (16384) (425984) (884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (753664) (606208) (32768) (16384) (425984) (884736) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨23,23⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.leaf ⟨33,41⟩ ⟨88,10⟩ ⟨69,-18⟩ 5)) (.leaf ⟨23,20⟩ ⟨104,0⟩ ⟨0,0⟩ 3))
private theorem c_16 : checkTwoVarTree true (737280) (638976) (16384) (16384) (425984) (868352) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨24,21⟩ ⟨100,0⟩ ⟨28,-13⟩ 4) (.leaf ⟨23,19⟩ ⟨84,0⟩ ⟨29,-14⟩ 4)) (.splitX2 (.leaf ⟨24,21⟩ ⟨104,0⟩ ⟨29,-13⟩ 3) (.leaf ⟨24,21⟩ ⟨96,0⟩ ⟨29,-13⟩ 2))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨16,14⟩ ⟨46,0⟩ ⟨28,-11⟩ 3) .skip)) (.splitX2 (.splitY3 (.leaf ⟨11,10⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨16,14⟩ ⟨60,0⟩ ⟨26,-11⟩ 3))))
private theorem c_17 : checkTwoVarTree true (737280) (638976) (16384) (16384) (425984) (901120) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (737280) (638976) (16384) (16384) (425984) (884736) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨24,23⟩ ⟨96,2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨24,23⟩ ⟨120,4⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨23,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,7⟩ ⟨40,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨6,5⟩ ⟨24,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨6,5⟩ ⟨30,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_19 : checkTwoVarTree true (770048) (638976) (16384) (16384) (425984) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (753664) (638976) (32768) (16384) (425984) (884736) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_15 t_20
private theorem c_21 : checkTwoVarTree true (753664) (622592) (32768) (32768) (425984) (884736) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitX2 t_12 t_21
private theorem c_22 : checkTwoVarTree true (720896) (622592) (65536) (32768) (425984) (884736) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .splitY2 t_7 t_22
private theorem c_23 : checkTwoVarTree true (720896) (589824) (65536) (65536) (425984) (884736) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_7 c_22
private def t_24 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨43,35⟩ ⟨92,0⟩ ⟨36,-16⟩ 3)) (.splitY3 (.leaf ⟨50,93⟩ ⟨99,44⟩ ⟨128,0⟩ 3) (.splitX2 .skip (.leaf ⟨26,19⟩ ⟨44,0⟩ ⟨35,-16⟩ 3)))))) .skip) .skip))
private theorem c_24 : checkTwoVarTree true (720896) (557056) (65536) (32768) (491520) (884736) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨38,43⟩ ⟨52,4⟩ ⟨115,-36⟩ 3) .skip))) .skip) .skip) .skip)
private theorem c_25 : checkTwoVarTree true (688128) (622592) (32768) (32768) (491520) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨41,37⟩ ⟨128,4⟩ ⟨18,-6⟩ 2) (.leaf ⟨73,53⟩ ⟨102,-8⟩ ⟨116,-60⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨39,34⟩ ⟨76,0⟩ ⟨59,-25⟩ 4) (.leaf ⟨51,39⟩ ⟨112,0⟩ ⟨52,-23⟩ 2)) (.splitX2 (.leaf ⟨50,40⟩ ⟨128,0⟩ ⟨53,-22⟩ 2) (.leaf ⟨24,21⟩ ⟨88,2⟩ ⟨0,0⟩ 2))))
private theorem c_26 : checkTwoVarTree true (753664) (606208) (32768) (16384) (475136) (868352) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨7,20⟩ ⟨9,4⟩ ⟨48,4⟩ 4) (.leaf ⟨23,19⟩ ⟨88,-4⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨37,33⟩ ⟨52,0⟩ ⟨97,-39⟩ 3) (.leaf ⟨35,33⟩ ⟨44,0⟩ ⟨102,-38⟩ 3))) (.leaf ⟨24,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_27 : checkTwoVarTree true (753664) (638976) (32768) (16384) (475136) (868352) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (753664) (622592) (32768) (32768) (475136) (868352) (16384) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨14,33⟩ ⟨15,8⟩ ⟨68,8⟩ 3) (.leaf ⟨32,64⟩ ⟨48,21⟩ ⟨120,8⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨8,21⟩ ⟨0,0⟩ ⟨64,10⟩ 4) (.leaf ⟨11,21⟩ ⟨3,1⟩ ⟨66,2⟩ 3)) (.leaf ⟨24,19⟩ ⟨88,0⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (753664) (622592) (32768) (32768) (507904) (860160) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨50,53⟩ ⟨64,8⟩ ⟨126,-35⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨10,21⟩ ⟨9,3⟩ ⟨64,2⟩ 4) .skip) (.splitX3 (.leaf ⟨24,23⟩ ⟨104,4⟩ ⟨0,0⟩ 3) (.leaf ⟨18,43⟩ ⟨10,5⟩ ⟨128,16⟩ 4))))
private theorem c_30 : checkTwoVarTree true (753664) (622592) (32768) (32768) (507904) (876544) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (753664) (622592) (32768) (32768) (507904) (868352) (16384) (16384) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (753664) (622592) (32768) (32768) (491520) (868352) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨33,28⟩ ⟨80,0⟩ ⟨52,-23⟩ 2) .skip)))) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨32,29⟩ ⟨50,0⟩ ⟨99,-38⟩ 4)) .skip) .skip) (.splitY3 (.splitY2 (.leaf ⟨50,41⟩ ⟨128,0⟩ ⟨87,-36⟩ 3) (.leaf ⟨49,43⟩ ⟨96,0⟩ ⟨123,-48⟩ 4)) (.splitX3 (.leaf ⟨17,14⟩ ⟨58,0⟩ ⟨26,-11⟩ 2) (.splitY2 .skip (.leaf ⟨22,68⟩ ⟨77,48⟩ ⟨184,32⟩ 4)))))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨49,41⟩ ⟨90,0⟩ ⟨123,-46⟩ 3) (.leaf ⟨15,58⟩ ⟨29,21⟩ ⟨168,44⟩ 5)) .skip))))
private theorem c_33 : checkTwoVarTree true (753664) (622592) (32768) (32768) (491520) (901120) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (753664) (622592) (32768) (32768) (491520) (884736) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_25 t_34
private theorem c_35 : checkTwoVarTree true (720896) (622592) (65536) (32768) (491520) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_25 c_34
private def t_36 : TwoVarTree := .splitY2 t_24 t_35
private theorem c_36 : checkTwoVarTree true (720896) (589824) (65536) (65536) (491520) (884736) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_24 c_35
private def t_37 : TwoVarTree := .splitX3 t_23 t_36
private theorem c_37 : checkTwoVarTree true (720896) (589824) (65536) (65536) (458752) (884736) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_23 c_36
private def t_38 : TwoVarTree := .splitX2 t_0 t_37
private theorem c_38 : checkTwoVarTree true (655360) (589824) (131072) (65536) (458752) (884736) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_0 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (557056) (688128) (32768) (32768) (425984) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨5,20⟩ ⟨21,10⟩ ⟨52,6⟩ 6) (.leaf ⟨28,36⟩ ⟨64,4⟩ ⟨104,-25⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨8,23⟩ ⟨13,4⟩ ⟨92,2⟩ 4) (.leaf ⟨9,24⟩ ⟨0,0⟩ ⟨112,4⟩ 3)) (.leaf ⟨20,21⟩ ⟨124,-2⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨9,39⟩ ⟨45,22⟩ ⟨128,16⟩ 4) (.leaf ⟨9,24⟩ ⟨13,5⟩ ⟨104,8⟩ 6)))))
private theorem c_40 : checkTwoVarTree true (622592) (688128) (32768) (32768) (409600) (868352) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨11,27⟩ ⟨7,2⟩ ⟨128,14⟩ 7) (.splitX3 (.leaf ⟨5,12⟩ ⟨0,0⟩ ⟨52,0⟩ 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨5,12⟩ ⟨0,0⟩ ⟨60,2⟩ 4) .skip))))
private theorem c_41 : checkTwoVarTree true (622592) (688128) (32768) (32768) (442368) (868352) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (622592) (688128) (32768) (32768) (425984) (868352) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (589824) (688128) (65536) (32768) (425984) (868352) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 2))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_44 : checkTwoVarTree true (557056) (753664) (32768) (32768) (425984) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨10,11⟩ ⟨68,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨9,11⟩ ⟨72,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨7,30⟩ ⟨19,8⟩ ⟨144,24⟩ 8) (.leaf ⟨9,11⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)))
private theorem c_45 : checkTwoVarTree true (622592) (753664) (32768) (32768) (409600) (868352) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 4) (.leafQ3 3)))
private theorem c_46 : checkTwoVarTree true (622592) (753664) (32768) (32768) (442368) (868352) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (622592) (753664) (32768) (32768) (425984) (868352) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (589824) (753664) (65536) (32768) (425984) (868352) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (589824) (720896) (65536) (65536) (425984) (868352) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨8,24⟩ ⟨36,17⟩ ⟨96,12⟩ 4)) .skip)) .skip)) .skip))
private theorem c_50 : checkTwoVarTree true (589824) (688128) (65536) (32768) (425984) (901120) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.leafQ3 4) .skip))
private theorem c_51 : checkTwoVarTree true (557056) (753664) (32768) (32768) (425984) (901120) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨8,25⟩ ⟨11,4⟩ ⟨144,12⟩ 5) (.leafQ3 3)) (.splitX3 (.leaf ⟨8,24⟩ ⟨15,4⟩ ⟨120,0⟩ 5) (.leafQ3 6))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_52 : checkTwoVarTree true (622592) (753664) (32768) (32768) (409600) (892928) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨10,31⟩ ⟨68,29⟩ ⟨128,16⟩ 3) (.leaf ⟨2,10⟩ ⟨7,4⟩ ⟨54,12⟩ 5))) (.splitX2 (.leafQ3 3) (.leaf ⟨9,11⟩ ⟨96,0⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree true (622592) (753664) (32768) (32768) (409600) (909312) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (622592) (753664) (32768) (32768) (409600) (901120) (16384) (16384) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 2)) (.splitY2 (.splitX2 .skip (.leafQ3 7)) (.leafQ3 3)))
private theorem c_55 : checkTwoVarTree true (622592) (753664) (32768) (32768) (442368) (901120) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (622592) (753664) (32768) (32768) (425984) (901120) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_51 t_56
private theorem c_57 : checkTwoVarTree true (589824) (753664) (65536) (32768) (425984) (901120) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitY2 t_50 t_57
private theorem c_58 : checkTwoVarTree true (589824) (720896) (65536) (65536) (425984) (901120) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_50 c_57
private def t_59 : TwoVarTree := .splitY3 t_49 t_58
private theorem c_59 : checkTwoVarTree true (589824) (720896) (65536) (65536) (425984) (884736) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_49 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_60 : checkTwoVarTree true (589824) (720896) (65536) (65536) (491520) (868352) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5))))
private theorem c_61 : checkTwoVarTree true (589824) (720896) (65536) (65536) (491520) (901120) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (589824) (720896) (65536) (65536) (491520) (884736) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (589824) (720896) (65536) (65536) (458752) (884736) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨36,33⟩ ⟨148,-16⟩ ⟨37,-19⟩ 2) (.leaf ⟨23,26⟩ ⟨72,0⟩ ⟨53,-20⟩ 5)) (.leaf ⟨23,23⟩ ⟨76,0⟩ ⟨54,-19⟩ 5)) (.leaf ⟨11,10⟩ ⟨56,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨21,21⟩ ⟨128,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨22,21⟩ ⟨122,0⟩ ⟨0,0⟩ 1)))
private theorem c_64 : checkTwoVarTree true (688128) (688128) (32768) (32768) (409600) (868352) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,41⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨9,39⟩ ⟨8,5⟩ ⟨130,32⟩ 4)) (.leaf ⟨11,10⟩ ⟨52,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨21,21⟩ ⟨120,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨22,21⟩ ⟨112,-4⟩ ⟨0,0⟩ 1)))
private theorem c_65 : checkTwoVarTree true (688128) (688128) (32768) (32768) (442368) (860160) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨29,36⟩ ⟨64,4⟩ ⟨111,-35⟩ 3) .skip) (.splitX3 (.leaf ⟨15,41⟩ ⟨38,20⟩ ⟨120,16⟩ 8) (.leaf ⟨8,21⟩ ⟨13,6⟩ ⟨68,4⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨21,21⟩ ⟨116,-4⟩ ⟨15,-5⟩ 2) (.leaf ⟨9,24⟩ ⟨0,0⟩ ⟨112,16⟩ 4)) (.leaf ⟨22,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (688128) (688128) (32768) (32768) (442368) (876544) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (688128) (688128) (32768) (32768) (442368) (868352) (16384) (16384) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (688128) (688128) (32768) (32768) (425984) (868352) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨23,20⟩ ⟨110,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,11⟩ ⟨52,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨23,21⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_69 : checkTwoVarTree true (753664) (688128) (32768) (32768) (425984) (868352) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (720896) (688128) (65536) (32768) (425984) (868352) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,23⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨10,11⟩ ⟨68,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨72,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨21,22⟩ ⟨126,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨68,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨10,11⟩ ⟨66,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨10,11⟩ ⟨76,0⟩ ⟨0,0⟩ 2))))
private theorem c_71 : checkTwoVarTree true (688128) (753664) (32768) (32768) (425984) (868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1))
private theorem c_72 : checkTwoVarTree true (753664) (753664) (32768) (32768) (425984) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (720896) (753664) (65536) (32768) (425984) (868352) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (720896) (720896) (65536) (65536) (425984) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨37,37⟩ ⟨124,0⟩ ⟨109,-41⟩ 5) .skip))) .skip)
private theorem c_75 : checkTwoVarTree true (671744) (671744) (16384) (16384) (425984) (901120) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨23,22⟩ ⟨80,0⟩ ⟨52,-21⟩ 4) .skip) (.leaf ⟨24,22⟩ ⟨118,0⟩ ⟨29,-12⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨23,22⟩ ⟨84,-2⟩ ⟨53,-20⟩ 2) (.leaf ⟨23,22⟩ ⟨102,0⟩ ⟨52,-21⟩ 3)) (.leaf ⟨23,22⟩ ⟨92,0⟩ ⟨53,-21⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨37,40⟩ ⟨122,4⟩ ⟨96,-33⟩ 3) .skip)) (.splitY3 (.splitX3 (.leaf ⟨30,29⟩ ⟨68,0⟩ ⟨101,-40⟩ 3) (.leaf ⟨31,26⟩ ⟨42,0⟩ ⟨125,-46⟩ 4)) .skip)))
private theorem c_76 : checkTwoVarTree true (704512) (671744) (16384) (16384) (425984) (901120) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (688128) (671744) (32768) (16384) (425984) (901120) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 2) (.leaf ⟨26,23⟩ ⟨52,-2⟩ ⟨113,-41⟩ 5)) (.splitX3 (.splitY2 (.leaf ⟨22,23⟩ ⟨80,0⟩ ⟨85,-31⟩ 7) (.leaf ⟨22,23⟩ ⟨80,0⟩ ⟨89,-32⟩ 3)) (.splitY2 .skip (.leaf ⟨22,25⟩ ⟨52,0⟩ ⟨121,-41⟩ 4)))) (.splitY2 (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 2)))
private theorem c_78 : checkTwoVarTree true (688128) (704512) (32768) (16384) (409600) (901120) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨5,27⟩ ⟨33,20⟩ ⟨92,24⟩ 3) (.leaf ⟨14,29⟩ ⟨35,10⟩ ⟨120,0⟩ 3)) (.leaf ⟨23,26⟩ ⟨56,0⟩ ⟨97,-31⟩ 4)) (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨27,26⟩ ⟨56,0⟩ ⟨120,-43⟩ 4) (.leaf ⟨5,11⟩ ⟨39,12⟩ ⟨20,0⟩ 2)) (.leaf ⟨14,45⟩ ⟨80,40⟩ ⟨144,18⟩ 3))))
private theorem c_79 : checkTwoVarTree true (688128) (704512) (32768) (16384) (442368) (901120) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (688128) (704512) (32768) (16384) (425984) (901120) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (688128) (688128) (32768) (32768) (425984) (901120) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨23,22⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨68,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨24,23⟩ ⟨88,0⟩ ⟨53,-21⟩ 5) (.leaf ⟨24,21⟩ ⟨80,0⟩ ⟨53,-22⟩ 4)) (.splitY3 (.leaf ⟨23,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.splitY2 (.leaf ⟨11,10⟩ ⟨62,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_82 : checkTwoVarTree true (753664) (671744) (32768) (16384) (425984) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨11,10⟩ ⟨74,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_83 : checkTwoVarTree true (753664) (704512) (32768) (16384) (425984) (901120) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (753664) (688128) (32768) (32768) (425984) (901120) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (720896) (688128) (65536) (32768) (425984) (901120) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨72,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨13,29⟩ ⟨74,23⟩ ⟨108,0⟩ 5) (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨96,0⟩ ⟨0,0⟩ 4)))
private theorem c_86 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (901120) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.leaf ⟨10,11⟩ ⟨74,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)) (.splitY2 (.splitX2 (.leaf ⟨7,14⟩ ⟨29,9⟩ ⟨64,0⟩ 4) (.leaf ⟨10,11⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.leafQ3 8)))
private theorem c_87 : checkTwoVarTree true (688128) (753664) (32768) (32768) (442368) (901120) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (688128) (753664) (32768) (32768) (425984) (901120) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨11,11⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))
private theorem c_89 : checkTwoVarTree true (753664) (753664) (32768) (32768) (425984) (901120) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (720896) (753664) (65536) (32768) (425984) (901120) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_85 t_90
private theorem c_91 : checkTwoVarTree true (720896) (720896) (65536) (65536) (425984) (901120) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_85 c_90
private def t_92 : TwoVarTree := .splitY3 t_74 t_91
private theorem c_92 : checkTwoVarTree true (720896) (720896) (65536) (65536) (425984) (884736) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_74 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,12⟩ ⟨0,0⟩ ⟨48,4⟩ 3) .skip) (.splitX3 (.leaf ⟨10,23⟩ ⟨0,0⟩ ⟨84,8⟩ 4) (.leaf ⟨11,24⟩ ⟨0,0⟩ ⟨90,8⟩ 3))) (.splitX2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_93 : checkTwoVarTree true (688128) (688128) (32768) (32768) (475136) (860160) (16384) (8192) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨5,12⟩ ⟨8,3⟩ ⟨40,2⟩ 3) (.leaf ⟨5,12⟩ ⟨0,0⟩ ⟨50,4⟩ 4))) (.splitX2 (.leafQ3 4) (.leaf ⟨22,21⟩ ⟨114,-4⟩ ⟨14,-5⟩ 4)))
private theorem c_94 : checkTwoVarTree true (688128) (688128) (32768) (32768) (475136) (876544) (16384) (8192) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (688128) (688128) (32768) (32768) (475136) (868352) (16384) (16384) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3)))
private theorem c_96 : checkTwoVarTree true (688128) (688128) (32768) (32768) (507904) (868352) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (688128) (688128) (32768) (32768) (491520) (868352) (32768) (16384) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨23,20⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨23,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨23,21⟩ ⟨104,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨23,24⟩ ⟨120,4⟩ ⟨0,0⟩ 4) (.leaf ⟨12,11⟩ ⟨54,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨23,21⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_98 : checkTwoVarTree true (753664) (688128) (32768) (32768) (475136) (868352) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.leaf ⟨12,11⟩ ⟨50,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_99 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (860160) (16384) (8192) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,6⟩ ⟨0,0⟩ ⟨24,2⟩ 3) (.leafQ3 3)) (.leaf ⟨6,5⟩ ⟨28,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_100 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (876544) (16384) (8192) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (868352) (16384) (16384) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX3 t_98 t_101
private theorem c_102 : checkTwoVarTree true (753664) (688128) (32768) (32768) (491520) (868352) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitX2 t_97 t_102
private theorem c_103 : checkTwoVarTree true (720896) (688128) (65536) (32768) (491520) (868352) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨10,11⟩ ⟨68,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_104 : checkTwoVarTree true (688128) (753664) (32768) (32768) (475136) (868352) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_105 : checkTwoVarTree true (688128) (753664) (32768) (32768) (507904) (868352) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (688128) (753664) (32768) (32768) (491520) (868352) (32768) (16384) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))))
private theorem c_107 : checkTwoVarTree true (753664) (753664) (32768) (32768) (491520) (868352) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (720896) (753664) (65536) (32768) (491520) (868352) (32768) (16384) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_103 t_108
private theorem c_109 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (868352) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_103 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨9,40⟩ ⟨16,10⟩ ⟨140,36⟩ 4) .skip) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.leaf ⟨9,25⟩ ⟨0,0⟩ ⟨118,16⟩ 4) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨22,37⟩ ⟨34,9⟩ ⟨184,-8⟩ 4) (.leafQ3 4))))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))
private theorem c_110 : checkTwoVarTree true (688128) (688128) (32768) (32768) (491520) (901120) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨27,28⟩ ⟨42,2⟩ ⟨102,-34⟩ 3) (.leaf ⟨5,12⟩ ⟨6,3⟩ ⟨44,4⟩ 5)) (.leaf ⟨12,11⟩ ⟨62,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,10⟩ ⟨68,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_111 : checkTwoVarTree true (753664) (688128) (32768) (32768) (475136) (892928) (16384) (8192) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨14,12⟩ ⟨21,0⟩ ⟨58,-22⟩ 4)) (.splitY3 (.leaf ⟨3,16⟩ ⟨9,7⟩ ⟨60,18⟩ 5) .skip)) (.splitX3 (.leaf ⟨11,10⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨14,28⟩ ⟨61,24⟩ ⟨64,0⟩ 2))) (.splitX2 (.leaf ⟨5,9⟩ ⟨24,9⟩ ⟨32,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_112 : checkTwoVarTree true (753664) (688128) (32768) (32768) (475136) (909312) (16384) (8192) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (753664) (688128) (32768) (32768) (475136) (901120) (16384) (16384) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨11,24⟩ ⟨0,0⟩ ⟨104,8⟩ 6) (.leafQ3 4)) (.leaf ⟨26,22⟩ ⟨44,0⟩ ⟨103,-36⟩ 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_114 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (892928) (16384) (8192) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨24,21⟩ ⟨38,0⟩ ⟨120,-44⟩ 5) (.leaf ⟨12,25⟩ ⟨0,0⟩ ⟨128,8⟩ 5))) (.splitX2 (.leafQ3 6) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_115 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (909312) (16384) (8192) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (901120) (16384) (16384) t_116 = true := combine_splitY3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX3 t_113 t_116
private theorem c_117 : checkTwoVarTree true (753664) (688128) (32768) (32768) (491520) (901120) (32768) (16384) t_117 = true := combine_splitX3 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .splitX2 t_110 t_117
private theorem c_118 : checkTwoVarTree true (720896) (688128) (65536) (32768) (491520) (901120) (32768) (16384) t_118 = true := combine_splitX2 (by decide) c_110 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 6) (.splitY2 (.leafQ3 5) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_119 : checkTwoVarTree true (688128) (753664) (32768) (32768) (491520) (901120) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨11,11⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_120 : checkTwoVarTree true (753664) (753664) (32768) (32768) (491520) (901120) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (720896) (753664) (65536) (32768) (491520) (901120) (32768) (16384) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitY2 t_118 t_121
private theorem c_122 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (901120) (32768) (16384) t_122 = true := combine_splitY2 (by decide) c_118 c_121
private def t_123 : TwoVarTree := .splitY3 t_109 t_122
private theorem c_123 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (884736) (32768) (32768) t_123 = true := combine_splitY3 (by decide) c_109 c_122
private def t_124 : TwoVarTree := .splitX3 t_92 t_123
private theorem c_124 : checkTwoVarTree true (720896) (720896) (65536) (65536) (458752) (884736) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_92 c_123
private def t_125 : TwoVarTree := .splitX2 t_63 t_124
private theorem c_125 : checkTwoVarTree true (655360) (720896) (131072) (65536) (458752) (884736) (65536) (32768) t_125 = true := combine_splitX2 (by decide) c_63 c_124
private def t_126 : TwoVarTree := .splitY2 t_38 t_125
private theorem c_126 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (884736) (65536) (32768) t_126 = true := combine_splitY2 (by decide) c_38 c_125

def s3_tree_357 : TwoVarTree := t_126
theorem s3_cert_357 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (884736) (65536) (32768) s3_tree_357 = true := c_126

end DualSmale
