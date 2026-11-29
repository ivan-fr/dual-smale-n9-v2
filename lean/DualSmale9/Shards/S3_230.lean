import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,54⟩ ⟨200,18⟩ ⟨0,1⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨-5,90⟩ ⟨136,14⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨13,90⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨32,-6⟩ ⟨-9,-48⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨-3,74⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨5,72⟩ ⟨112,-18⟩ ⟨0,0⟩ 4))) (.leaf ⟨23,-1⟩ ⟨1,-36⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (540672) (860160) (16384) (8192) (-1015808) (16384) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨96,-8⟩ ⟨-14,-151⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,85⟩ ⟨128,0⟩ ⟨0,0⟩ 8))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨5,74⟩ ⟨114,-14⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨14,55⟩ ⟨218,36⟩ ⟨0,1⟩ 2))) (.leaf ⟨6,29⟩ ⟨52,-2⟩ ⟨0,0⟩ 6))) (.leaf ⟨48,-8⟩ ⟨-7,-80⟩ ⟨0,0⟩ 3))
private theorem c_1 : checkTwoVarTree true (540672) (860160) (16384) (8192) (-1015808) (49152) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (540672) (860160) (16384) (8192) (-1015808) (32768) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.leaf ⟨8,56⟩ ⟨218,34⟩ ⟨0,1⟩ 4)
private theorem c_3 : checkTwoVarTree true (540672) (876544) (16384) (8192) (-1015808) (32768) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-1015808) (32768) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,59⟩ ⟨218,10⟩ ⟨0,1⟩ 2) (.leaf ⟨22,61⟩ ⟨128,-14⟩ ⟨0,0⟩ 4)) (.leaf ⟨20,-4⟩ ⟨1,-40⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨21,49⟩ ⟨218,20⟩ ⟨0,1⟩ 2) (.leaf ⟨11,39⟩ ⟨84,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨6,6⟩ ⟨158,-52⟩ ⟨1,0⟩ 5)))
private theorem c_5 : checkTwoVarTree true (573440) (860160) (16384) (8192) (-1015808) (32768) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨18,65⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨-1,64⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨7,8⟩ ⟨130,-32⟩ ⟨1,0⟩ 4)) (.leaf ⟨2,4⟩ ⟨164,-26⟩ ⟨1,0⟩ 3)))
private theorem c_6 : checkTwoVarTree true (573440) (876544) (16384) (8192) (-1015808) (32768) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-1015808) (32768) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (32768) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX2 (.leaf ⟨12,71⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,44⟩ ⟨112,-2⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (32768) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (32768) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨11,74⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨7,51⟩ ⟨218,50⟩ ⟨0,1⟩ 2)))) (.leaf ⟨15,53⟩ ⟨218,16⟩ ⟨0,1⟩ 3)) (.leaf ⟨29,70⟩ ⟨136,-18⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨10,57⟩ ⟨218,10⟩ ⟨0,1⟩ 8) (.leaf ⟨11,62⟩ ⟨112,-16⟩ ⟨0,0⟩ 6)))
private theorem c_11 : checkTwoVarTree true (540672) (860160) (16384) (8192) (-1015808) (98304) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,44⟩ ⟨218,50⟩ ⟨0,1⟩ 3) (.leaf ⟨5,31⟩ ⟨64,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨8,12⟩ ⟨190,-46⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨9,51⟩ ⟨218,16⟩ ⟨0,1⟩ 2) (.leaf ⟨2,63⟩ ⟨136,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨-7,67⟩ ⟨146,18⟩ ⟨0,0⟩ 3)))
private theorem c_12 : checkTwoVarTree true (540672) (876544) (16384) (8192) (-1015808) (98304) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-1015808) (98304) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨18,51⟩ ⟨218,22⟩ ⟨0,1⟩ 2) (.leaf ⟨17,61⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,31⟩ ⟨72,-6⟩ ⟨0,0⟩ 4)) (.leaf ⟨10,33⟩ ⟨76,-2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨18,59⟩ ⟨124,-4⟩ ⟨0,0⟩ 6) (.leaf ⟨1,62⟩ ⟨128,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,8⟩ ⟨136,-36⟩ ⟨1,0⟩ 4)) (.leaf ⟨3,14⟩ ⟨32,-1⟩ ⟨0,0⟩ 3)))
private theorem c_14 : checkTwoVarTree true (573440) (860160) (16384) (8192) (-1015808) (98304) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨10,55⟩ ⟨128,-12⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨15,12⟩ ⟨178,-74⟩ ⟨1,0⟩ 3) (.leaf ⟨2,2⟩ ⟨124,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨1,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (573440) (876544) (16384) (8192) (-1015808) (98304) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-1015808) (98304) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (98304) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX2 (.leaf ⟨12,55⟩ ⟨124,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨13,44⟩ ⟨126,-2⟩ ⟨0,0⟩ 2))
private theorem c_18 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (98304) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (98304) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (65536) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,64⟩ ⟨128,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨4,33⟩ ⟨72,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,10⟩ ⟨166,-18⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨5,66⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨170,-20⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨1,21⟩ ⟨54,4⟩ ⟨0,0⟩ 5) (.leaf ⟨2,43⟩ ⟨118,12⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨9,42⟩ ⟨112,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_21 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-1015808) (32768) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.leaf ⟨5,13⟩ ⟨44,-8⟩ ⟨0,0⟩ 3)
private theorem c_22 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-950272) (32768) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (32768) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-21,65⟩ ⟨148,46⟩ ⟨0,0⟩ 4) (.leaf ⟨2,10⟩ ⟨110,-2⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨168,-4⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨3,12⟩ ⟨130,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨4,12⟩ ⟨140,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨178,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨2,43⟩ ⟨126,20⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_24 : checkTwoVarTree true (540672) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.leaf ⟨5,21⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip)
private theorem c_25 : checkTwoVarTree true (573440) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-1015808) (98304) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨218,56⟩ ⟨1,0⟩ 4) (.leaf ⟨11,26⟩ ⟨122,-14⟩ ⟨0,0⟩ 2))
private theorem c_27 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-950272) (98304) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (98304) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_23 t_28
private theorem c_29 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (65536) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitY2 t_20 t_29
private theorem c_30 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-983040) (65536) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_20 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,57⟩ ⟨128,12⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨21,41⟩ ⟨110,-22⟩ ⟨0,0⟩ 5) (.leaf ⟨4,9⟩ ⟨152,-8⟩ ⟨1,0⟩ 3))) .skip) .skip) (.leaf ⟨11,26⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,23⟩ ⟨57,2⟩ ⟨0,0⟩ 6) (.leaf ⟨5,42⟩ ⟨112,20⟩ ⟨0,0⟩ 8)) .skip) .skip) (.leaf ⟨11,26⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_31 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-983040) (65536) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-983040) (65536) (65536) (65536) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨37,-122⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_33 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-851968) (65536) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (65536) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,43⟩ ⟨218,34⟩ ⟨0,1⟩ 3)) (.splitX2 (.leaf ⟨25,54⟩ ⟨218,0⟩ ⟨0,1⟩ 2) (.leaf ⟨10,22⟩ ⟨166,-28⟩ ⟨1,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨13,43⟩ ⟨216,24⟩ ⟨0,1⟩ 3)) (.leaf ⟨11,51⟩ ⟨218,42⟩ ⟨0,1⟩ 3)))
private theorem c_35 : checkTwoVarTree true (540672) (860160) (16384) (8192) (-1015808) (163840) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨100,-16⟩ ⟨1,0⟩ 7) (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨96,-4⟩ ⟨1,0⟩ 4))) (.leaf ⟨3,12⟩ ⟨116,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨5,32⟩ ⟨72,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,56⟩ ⟨128,-8⟩ ⟨0,0⟩ 4))
private theorem c_36 : checkTwoVarTree true (540672) (876544) (16384) (8192) (-1015808) (147456) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨5,12⟩ ⟨142,-16⟩ ⟨1,0⟩ 7) (.leaf ⟨4,12⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨166,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨172,-8⟩ ⟨1,0⟩ 3)))
private theorem c_37 : checkTwoVarTree true (540672) (876544) (16384) (8192) (-1015808) (180224) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (540672) (876544) (16384) (8192) (-1015808) (163840) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-1015808) (163840) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,61⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,54⟩ ⟨128,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,55⟩ ⟨128,-14⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨7,7⟩ ⟨138,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨6,10⟩ ⟨128,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨16,55⟩ ⟨144,4⟩ ⟨0,0⟩ 6)))
private theorem c_40 : checkTwoVarTree true (573440) (860160) (16384) (8192) (-1015808) (163840) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,12⟩ ⟨130,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨132,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨1,0⟩ 3)))
private theorem c_41 : checkTwoVarTree true (573440) (876544) (16384) (8192) (-1015808) (163840) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-1015808) (163840) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (163840) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.leaf ⟨7,58⟩ ⟨136,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨13,44⟩ ⟨136,-6⟩ ⟨0,0⟩ 3))
private theorem c_44 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (163840) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,52⟩ ⟨218,20⟩ ⟨0,1⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨9,24⟩ ⟨158,-30⟩ ⟨1,0⟩ 4) (.leaf ⟨0,43⟩ ⟨208,64⟩ ⟨0,1⟩ 2)) (.leaf ⟨8,9⟩ ⟨144,-16⟩ ⟨1,0⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨5,30⟩ ⟨214,84⟩ ⟨0,1⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨156,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨166,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨5,39⟩ ⟨218,46⟩ ⟨0,1⟩ 4)))
private theorem c_46 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,8⟩ ⟨120,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨3,6⟩ ⟨168,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨11,14⟩ ⟨174,-26⟩ ⟨1,0⟩ 3) (.leaf ⟨8,13⟩ ⟨188,-16⟩ ⟨1,0⟩ 2)))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_47 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (229376) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨12,43⟩ ⟨140,-4⟩ ⟨0,0⟩ 5))
private theorem c_49 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (229376) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (229376) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (196608) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,0⟩ 3))) (.leaf ⟨2,5⟩ ⟨182,12⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_52 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-1015808) (163840) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨216,80⟩ ⟨1,0⟩ 4) (.leaf ⟨11,26⟩ ⟨144,0⟩ ⟨0,0⟩ 2))
private theorem c_53 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (163840) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,0⟩ 6) (.leaf ⟨5,28⟩ ⟨146,20⟩ ⟨0,0⟩ 2)))
private theorem c_55 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (229376) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (196608) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_51 t_56
private theorem c_57 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-983040) (196608) (65536) (65536) t_57 = true := combine_splitY2 (by decide) c_51 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨17,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,40⟩ ⟨116,30⟩ ⟨0,0⟩ 6)) .skip) .skip) (.leaf ⟨11,25⟩ ⟨124,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) .skip) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨218,88⟩ ⟨1,0⟩ 5) .skip))) .skip)
private theorem c_58 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-983040) (196608) (65536) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-983040) (196608) (65536) (65536) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_60 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-851968) (196608) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (196608) (131072) (65536) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_34 t_61
private theorem c_62 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (131072) (131072) (131072) t_62 = true := combine_splitY3 (by decide) c_34 c_61

def s3_tree_230 : TwoVarTree := t_62
theorem s3_cert_230 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_230 = true := c_62

end DualSmale
