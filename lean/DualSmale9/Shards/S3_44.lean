import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨8,45⟩ ⟨0,0⟩ ⟨64,0⟩ 8) (.splitX3 (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨-17,-143⟩ 3) (.leaf ⟨29,76⟩ ⟨0,0⟩ ⟨128,-32⟩ 3))) (.splitX2 (.leaf ⟨16,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨17,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY2 (.leaf ⟨12,53⟩ ⟨0,1⟩ ⟨218,36⟩ 3) (.splitX2 (.leaf ⟨8,49⟩ ⟨0,1⟩ ⟨218,44⟩ 3) (.splitX3 (.leaf ⟨3,31⟩ ⟨0,0⟩ ⟨56,-4⟩ 3) .skip))))
private theorem c_0 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (540672) (868352) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨17,61⟩ ⟨0,0⟩ ⟨112,-14⟩ 3) (.leaf ⟨22,61⟩ ⟨0,0⟩ ⟨128,-14⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨120,-10⟩ 4) (.leaf ⟨11,39⟩ ⟨0,0⟩ ⟨84,-4⟩ 4)) (.splitX3 (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨120,-8⟩ 4) .skip))) (.splitY2 (.leaf ⟨18,65⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 (.splitX3 (.leaf ⟨-1,64⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨7,8⟩ ⟨1,0⟩ ⟨130,-32⟩ 4)) .skip)))
private theorem c_1 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (573440) (868352) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (557056) (868352) (32768) (16384) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (557056) (868352) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (557056) (868352) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨11,60⟩ ⟨0,1⟩ ⟨218,28⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨120,-14⟩ 3) (.leaf ⟨10,63⟩ ⟨0,0⟩ ⟨128,-16⟩ 4)) (.splitX3 (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨120,-10⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) (.leaf ⟨5,32⟩ ⟨0,0⟩ ⟨72,0⟩ 4)) (.splitX3 (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨128,-4⟩ 4) (.leaf ⟨6,11⟩ ⟨1,0⟩ ⟨132,-16⟩ 6)))))
private theorem c_5 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (540672) (868352) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,-6⟩ 3) (.leaf ⟨11,31⟩ ⟨0,0⟩ ⟨72,-6⟩ 4)) (.splitX3 (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,-4⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨68,-2⟩ 4) (.leaf ⟨8,8⟩ ⟨1,0⟩ ⟨136,-36⟩ 4)) (.splitX3 (.leaf ⟨19,22⟩ ⟨1,0⟩ ⟨176,-72⟩ 3) .skip)))
private theorem c_6 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (573440) (860160) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨10,55⟩ ⟨0,0⟩ ⟨128,-12⟩ 7) .skip) (.splitX2 (.splitX3 (.leaf ⟨15,12⟩ ⟨1,0⟩ ⟨178,-74⟩ 3) (.leaf ⟨2,2⟩ ⟨1,0⟩ ⟨124,-8⟩ 4)) .skip))
private theorem c_7 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (573440) (876544) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (573440) (868352) (16384) (16384) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (557056) (868352) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (557056) (868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (557056) (868352) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_4 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (868352) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨128,-12⟩ 4) (.leaf ⟨4,33⟩ ⟨0,0⟩ ⟨72,-8⟩ 3)) .skip) (.splitX2 (.leaf ⟨5,66⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)) (.splitY2 (.leaf ⟨1,21⟩ ⟨0,0⟩ ⟨54,4⟩ 5) (.leaf ⟨2,43⟩ ⟨0,0⟩ ⟨118,12⟩ 5))) (.splitY3 (.leaf ⟨9,42⟩ ⟨0,0⟩ ⟨112,0⟩ 4) .skip)) .skip)
private theorem c_13 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (557056) (901120) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-21,65⟩ ⟨0,0⟩ ⟨148,46⟩ 4) (.leaf ⟨2,10⟩ ⟨1,0⟩ ⟨110,-2⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨130,-2⟩ 5) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨140,-2⟩ 3)) .skip)) (.splitY2 (.leaf ⟨2,43⟩ ⟨0,0⟩ ⟨126,20⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.leaf ⟨5,21⟩ ⟨0,0⟩ ⟨64,0⟩ 4) .skip)) .skip)
private theorem c_14 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (557056) (901120) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (901120) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,57⟩ ⟨0,0⟩ ⟨128,12⟩ 7) (.splitX2 (.leaf ⟨21,41⟩ ⟨0,0⟩ ⟨110,-22⟩ 5) .skip)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,14⟩ ⟨0,0⟩ ⟨40,-6⟩ 5) .skip) (.leaf ⟨5,42⟩ ⟨0,0⟩ ⟨112,20⟩ 8)) .skip) .skip) .skip)) .skip)
private theorem c_17 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (589824) (884736) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (589824) (884736) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (589824) (884736) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.leaf ⟨11,53⟩ ⟨0,1⟩ ⟨218,30⟩ 3)
private theorem c_21 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (540672) (860160) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,8⟩ ⟨1,0⟩ ⟨152,-26⟩ 4) (.leaf ⟨2,4⟩ ⟨1,0⟩ ⟨116,-8⟩ 4)) (.splitX3 (.leaf ⟨5,12⟩ ⟨1,0⟩ ⟨156,-16⟩ 4) (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨128,0⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨5,6⟩ ⟨1,0⟩ ⟨152,-16⟩ 4) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨164,-22⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 4) (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨140,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (540672) (876544) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (540672) (868352) (16384) (16384) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,9⟩ ⟨1,0⟩ ⟨132,-24⟩ 4) (.leaf ⟨13,54⟩ ⟨0,0⟩ ⟨128,-14⟩ 3)) (.splitX3 (.leaf ⟨2,63⟩ ⟨0,0⟩ ⟨132,6⟩ 3) (.leaf ⟨13,56⟩ ⟨0,0⟩ ⟨138,8⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨7,12⟩ ⟨1,0⟩ ⟨148,-24⟩ 3) (.leaf ⟨6,10⟩ ⟨1,0⟩ ⟨128,-2⟩ 4)) (.splitX3 (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨134,0⟩ 4) (.leaf ⟨13,54⟩ ⟨0,0⟩ ⟨136,-6⟩ 4))))
private theorem c_24 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (573440) (860160) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,12⟩ ⟨1,0⟩ ⟨130,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨178,-16⟩ 5)))
private theorem c_25 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (573440) (876544) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (573440) (868352) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (557056) (868352) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) .skip) .skip)) .skip) .skip)
private theorem c_28 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (557056) (868352) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (557056) (868352) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,10⟩ ⟨1,0⟩ ⟨132,0⟩ 3) (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨134,-2⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,-2⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)) (.splitX3 (.leaf ⟨2,4⟩ ⟨1,0⟩ ⟨160,0⟩ 3) (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨154,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (540672) (860160) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨5,37⟩ ⟨0,1⟩ ⟨218,58⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨160,-2⟩ 4) (.leaf ⟨5,7⟩ ⟨1,0⟩ ⟨194,-24⟩ 3))) (.splitX2 (.leaf ⟨5,37⟩ ⟨0,1⟩ ⟨218,46⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_31 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (540672) (876544) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (540672) (868352) (16384) (16384) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨11,14⟩ ⟨1,0⟩ ⟨188,-40⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3)) (.splitX3 (.leaf ⟨3,6⟩ ⟨1,0⟩ ⟨168,-8⟩ 3) (.leaf ⟨8,13⟩ ⟨1,0⟩ ⟨188,-16⟩ 2))))
private theorem c_33 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (573440) (860160) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)
private theorem c_34 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (573440) (876544) (16384) (8192) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (573440) (868352) (16384) (16384) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (557056) (868352) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨152,0⟩ 4) (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨162,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) .skip))) .skip)
private theorem c_37 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (557056) (868352) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (557056) (868352) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_29 t_38
private theorem c_39 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (868352) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨142,0⟩ 5) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨182,12⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) .skip)
private theorem c_40 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (557056) (901120) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨186,32⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip)
private theorem c_41 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (557056) (901120) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (901120) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (884736) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨17,40⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨1,40⟩ ⟨0,0⟩ ⟨116,30⟩ 6)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) .skip) .skip) .skip)) .skip)
private theorem c_44 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (589824) (884736) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (589824) (884736) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (589824) (884736) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_20 t_47
private theorem c_48 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (884736) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_20 c_47

def s3_tree_44 : TwoVarTree := t_48
theorem s3_cert_44 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (884736) (65536) (32768) s3_tree_44 = true := c_48

end DualSmale
