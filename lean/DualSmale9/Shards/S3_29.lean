import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,-27⟩ 4)
private theorem c_0 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨94,18⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨54,2⟩ ⟨0,0⟩ ⟨5,-42⟩ 3) (.splitY3 (.leaf ⟨63,102⟩ ⟨0,1⟩ ⟨180,-36⟩ 3) (.leaf ⟨23,127⟩ ⟨0,0⟩ ⟨128,-4⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (819200) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨19,-83⟩ 3) (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨13,-38⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))
private theorem c_3 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (491520) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨56,2⟩ ⟨0,0⟩ ⟨10,-41⟩ 3) (.splitY3 (.leaf ⟨51,115⟩ ⟨0,1⟩ ⟨218,0⟩ 3) (.leaf ⟨124,6⟩ ⟨0,0⟩ ⟨34,-115⟩ 3))))
private theorem c_4 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (491520) (802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (802816) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-113⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨24,-113⟩ 8)) (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨3,-14⟩ 4) (.leaf ⟨-1,0⟩ ⟨44,-28⟩ ⟨0,1⟩ 4)) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨3,-14⟩ 5))) (.splitY3 (.leaf ⟨126,6⟩ ⟨0,0⟩ ⟨34,-123⟩ 3) (.leaf ⟨106,-22⟩ ⟨0,0⟩ ⟨-13,-127⟩ 4)))
private theorem c_6 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (491520) (835584) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨17,-94⟩ 2) (.leaf ⟨126,6⟩ ⟨0,0⟩ ⟨27,-125⟩ 3)) (.splitY3 (.leaf ⟨128,12⟩ ⟨0,0⟩ ⟨35,-123⟩ 3) (.leaf ⟨70,-12⟩ ⟨0,0⟩ ⟨-5,-82⟩ 4)))
private theorem c_7 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (491520) (835584) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (491520) (835584) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨27,-125⟩ 2) (.leaf ⟨6,111⟩ ⟨0,0⟩ ⟨130,14⟩ 3)) (.splitY3 (.leaf ⟨26,111⟩ ⟨0,0⟩ ⟨128,-6⟩ 3) (.leaf ⟨112,-30⟩ ⟨0,0⟩ ⟨-26,-151⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨15,128⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨-1,111⟩ ⟨0,0⟩ ⟨128,16⟩ 3)) (.splitY3 (.leaf ⟨31,113⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨112,-14⟩ ⟨0,0⟩ ⟨-9,-144⟩ 5))))
private theorem c_9 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (491520) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (835584) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (819200) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX3 t_2 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (458752) (819200) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨126,8⟩ ⟨0,0⟩ 6) (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨5,-64⟩ 7)) (.leaf ⟨60,0⟩ ⟨0,0⟩ ⟨5,-57⟩ 8)) (.splitY3 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨5,-60⟩ 2) (.leaf ⟨-13,109⟩ ⟨0,0⟩ ⟨128,16⟩ 3))) (.splitY3 (.leaf ⟨120,12⟩ ⟨0,0⟩ ⟨18,-127⟩ 3) (.leaf ⟨104,6⟩ ⟨0,0⟩ ⟨10,-127⟩ 4)))
private theorem c_13 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (425984) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨12,-121⟩ 2) (.leaf ⟨7,59⟩ ⟨0,0⟩ ⟨64,-4⟩ 3)) (.splitY3 (.leaf ⟨-3,128⟩ ⟨0,0⟩ ⟨128,26⟩ 3) (.leaf ⟨4,54⟩ ⟨0,0⟩ ⟨64,-1⟩ 4)))
private theorem c_14 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (425984) (868352) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (425984) (868352) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨12,-127⟩ 3) (.leaf ⟨114,-8⟩ ⟨0,0⟩ ⟨-3,-144⟩ 3)) (.splitY3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨23,-127⟩ 3) (.leaf ⟨3,85⟩ ⟨0,0⟩ ⟨114,2⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨13,-131⟩ 3) (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨15,-127⟩ 3)) (.splitY3 (.leaf ⟨112,6⟩ ⟨0,0⟩ ⟨21,-126⟩ 3) (.leaf ⟨116,6⟩ ⟨0,0⟩ ⟨13,-152⟩ 5))))
private theorem c_16 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (425984) (868352) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (868352) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨112,2⟩ ⟨0,0⟩ ⟨11,-148⟩ 5) (.splitY2 (.leaf ⟨12,93⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨6,47⟩ ⟨0,0⟩ ⟨64,0⟩ 4)))
private theorem c_18 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (409600) (901120) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨-1,84⟩ ⟨0,0⟩ ⟨116,-2⟩ 6) (.leaf ⟨-1,85⟩ ⟨0,0⟩ ⟨122,0⟩ 7)) (.splitY2 (.leaf ⟨-7,93⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨-4,31⟩ ⟨0,0⟩ ⟨54,6⟩ 3) (.leaf ⟨-1,39⟩ ⟨0,0⟩ ⟨68,-6⟩ 3)) (.splitX3 (.leaf ⟨-7,76⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨1,78⟩ ⟨0,0⟩ ⟨136,-8⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (442368) (901120) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (425984) (901120) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨20,-143⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨-2,93⟩ ⟨0,0⟩ ⟨136,6⟩ 6) .skip) (.leaf ⟨7,47⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitY3 (.splitY2 (.leaf ⟨-1,84⟩ ⟨0,0⟩ ⟨112,0⟩ 7) (.splitX2 (.leaf ⟨-2,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)) .skip))
private theorem c_21 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (425984) (901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (425984) (901120) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨15,93⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨2,31⟩ ⟨0,0⟩ ⟨48,-6⟩ 7) (.splitX2 (.leaf ⟨2,31⟩ ⟨0,0⟩ ⟨52,-6⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 4)))))
private theorem c_23 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (409600) (901120) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.leaf ⟨-3,92⟩ ⟨0,0⟩ ⟨128,0⟩ 4)
private theorem c_24 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (442368) (892928) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨128,-18⟩ 4) (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨144,-16⟩ 4)) (.splitX3 (.leaf ⟨-7,79⟩ ⟨0,0⟩ ⟨144,8⟩ 3) (.leaf ⟨0,12⟩ ⟨1,0⟩ ⟨128,0⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨120,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 4))))
private theorem c_25 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (442368) (909312) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (442368) (901120) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (425984) (901120) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 3) (.leaf ⟨9,66⟩ ⟨0,1⟩ ⟨218,14⟩ 4)) (.splitY3 (.leaf ⟨-1,92⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip))
private theorem c_28 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (425984) (901120) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (425984) (901120) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_22 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (901120) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_22 c_29
private def t_31 : TwoVarTree := .splitY3 t_17 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (884736) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_17 c_30
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨110,2⟩ ⟨0,0⟩ ⟨18,-133⟩ 5) (.splitY2 (.leaf ⟨104,-24⟩ ⟨0,0⟩ ⟨-27,-141⟩ 8) (.splitX2 (.leaf ⟨-8,45⟩ ⟨0,0⟩ ⟨64,14⟩ 5) (.leaf ⟨3,90⟩ ⟨0,0⟩ ⟨128,2⟩ 5))))
private theorem c_32 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (475136) (868352) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-17,-127⟩ 3) (.splitX2 (.leaf ⟨0,45⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨-1,89⟩ ⟨0,0⟩ ⟨124,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨-5,92⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨-8,93⟩ ⟨0,0⟩ ⟨144,24⟩ 3) (.leaf ⟨1,78⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.leaf ⟨-4,93⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_33 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (507904) (868352) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (491520) (868352) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨106,10⟩ ⟨0,0⟩ ⟨26,-125⟩ 5) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-12,-63⟩ 4) (.splitX2 (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨1,-158⟩ 5) .skip))) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-14,-127⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-14,-127⟩ 6)) .skip))
private theorem c_35 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (491520) (868352) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (491520) (868352) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 3) (.splitY2 (.leaf ⟨16,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨4,23⟩ ⟨0,0⟩ ⟨32,0⟩ 4)))
private theorem c_37 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (475136) (868352) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.leaf ⟨1,91⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨1,92⟩ ⟨0,0⟩ ⟨128,0⟩ 4))
private theorem c_38 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (507904) (860160) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨17,45⟩ ⟨0,1⟩ ⟨218,22⟩ 2) (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨116,0⟩ 3)) (.splitX3 (.leaf ⟨-5,78⟩ ⟨0,0⟩ ⟨126,0⟩ 3) (.leaf ⟨1,62⟩ ⟨0,0⟩ ⟨112,-4⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨17,70⟩ ⟨0,0⟩ ⟨136,-12⟩ 3) (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨124,4⟩ 3)) (.splitX3 (.leaf ⟨9,35⟩ ⟨0,0⟩ ⟨68,-6⟩ 3) (.leaf ⟨3,63⟩ ⟨0,0⟩ ⟨122,-4⟩ 3))))
private theorem c_39 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (507904) (876544) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (507904) (868352) (16384) (16384) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (491520) (868352) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨116,-16⟩ ⟨0,0⟩ ⟨-9,-155⟩ 8) (.splitY2 (.splitX2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨-2,-81⟩ 5) .skip) (.leaf ⟨9,46⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,45⟩ ⟨0,0⟩ ⟨64,0⟩ 5) .skip) (.leaf ⟨3,91⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip))
private theorem c_42 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (491520) (868352) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (491520) (868352) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_36 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (868352) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨3,23⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.leaf ⟨13,92⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨8,54⟩ ⟨0,1⟩ ⟨218,24⟩ 3))
private theorem c_45 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (475136) (892928) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,78⟩ ⟨0,0⟩ ⟨140,-8⟩ 3) (.leaf ⟨0,3⟩ ⟨1,1⟩ ⟨210,60⟩ 4)) (.splitX3 (.leaf ⟨2,39⟩ ⟨0,0⟩ ⟨68,-4⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨5,71⟩ ⟨0,0⟩ ⟨136,0⟩ 3) (.leaf ⟨8,63⟩ ⟨0,0⟩ ⟨128,-8⟩ 4)) (.splitX3 (.leaf ⟨4,71⟩ ⟨0,0⟩ ⟨132,-6⟩ 3) .skip)))
private theorem c_46 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (475136) (909312) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (475136) (901120) (16384) (16384) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,13⟩ ⟨1,1⟩ ⟨204,56⟩ 4) (.leaf ⟨2,13⟩ ⟨1,1⟩ ⟨204,64⟩ 8)) (.splitX3 (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨56,-10⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨15,62⟩ ⟨0,0⟩ ⟨128,-4⟩ 4) (.leaf ⟨-3,64⟩ ⟨0,0⟩ ⟨128,8⟩ 4)) (.splitX3 (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨62,-6⟩ 4) .skip)))
private theorem c_48 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (507904) (892928) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,3⟩ ⟨1,1⟩ ⟨204,64⟩ 4) (.leaf ⟨4,5⟩ ⟨1,0⟩ ⟨144,-58⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,-32⟩ 7) (.leaf ⟨5,20⟩ ⟨0,0⟩ ⟨52,0⟩ 3)) .skip))
private theorem c_49 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (507904) (909312) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (507904) (901120) (16384) (16384) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (491520) (901120) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (491520) (901120) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (491520) (901120) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.leaf ⟨8,61⟩ ⟨0,1⟩ ⟨218,0⟩ 3)
private theorem c_54 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (475136) (892928) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,12⟩ ⟨1,0⟩ ⟨112,0⟩ 5) (.leaf ⟨-1,8⟩ ⟨0,0⟩ ⟨16,0⟩ 3)) (.splitX3 (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨144,-16⟩ 4) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨142,-16⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 5))))
private theorem c_55 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (475136) (909312) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (475136) (901120) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,63⟩ ⟨0,0⟩ ⟨128,22⟩ 4) (.leaf ⟨-3,65⟩ ⟨0,0⟩ ⟨136,8⟩ 4)) (.splitX3 (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨128,24⟩ 4) (.leaf ⟨-2,65⟩ ⟨0,0⟩ ⟨136,8⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨-1,63⟩ ⟨0,0⟩ ⟨130,8⟩ 3) (.leaf ⟨-3,66⟩ ⟨0,0⟩ ⟨152,32⟩ 5)) (.splitX3 (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨128,2⟩ 3) (.leaf ⟨-2,65⟩ ⟨0,0⟩ ⟨144,12⟩ 4))))
private theorem c_57 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (507904) (892928) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,39⟩ ⟨0,1⟩ ⟨218,42⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨8,39⟩ ⟨0,1⟩ ⟨218,36⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 4)) .skip))
private theorem c_58 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (507904) (909312) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (507904) (901120) (16384) (16384) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (491520) (901120) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (491520) (901120) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (491520) (901120) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_53 t_62
private theorem c_63 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (901120) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_53 c_62
private def t_64 : TwoVarTree := .splitY3 t_44 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (884736) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_44 c_63
private def t_65 : TwoVarTree := .splitX3 t_31 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (458752) (884736) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_31 c_64
private def t_66 : TwoVarTree := .splitY3 t_12 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (458752) (851968) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_12 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-27⟩ 7) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨11,-84⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨38,-5⟩ ⟨0,0⟩ ⟨3,-28⟩ 3) .skip) .skip)) .skip)) .skip)
private theorem c_67 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (458752) (851968) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (458752) (851968) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_66 c_67

def s3_tree_29 : TwoVarTree := t_68
theorem s3_cert_29 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (458752) (851968) (65536) (65536) s3_tree_29 = true := c_68

end DualSmale
