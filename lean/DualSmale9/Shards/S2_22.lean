import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,64⟩ 5) (.leaf ⟨-13,-108⟩ ⟨0,0⟩ ⟨128,-20⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨-2,-23⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.leaf ⟨-7,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨-8,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX3 (.leaf ⟨100,-20⟩ ⟨0,0⟩ ⟨25,143⟩ 3) (.leaf ⟨96,28⟩ ⟨0,0⟩ ⟨-49,139⟩ 3)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,127⟩ 4)))
private theorem c_0 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (425984) (-901120) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,127⟩ 5) (.leaf ⟨-16,-109⟩ ⟨0,0⟩ ⟨128,-16⟩ 4)) (.splitY3 .skip (.leaf ⟨-1,-64⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))
private theorem c_1 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (425984) (-901120) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (425984) (-901120) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨84,-32⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,10⟩ ⟨-2,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-22⟩ ⟨-2,0⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-24⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨114,2⟩ ⟨0,0⟩ ⟨5,144⟩ 4) (.leaf ⟨-7,-124⟩ ⟨0,0⟩ ⟨136,-8⟩ 3)))
private theorem c_3 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (409600) (-901120) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨100,-10⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 4)) (.splitY3 (.leaf ⟨2,-107⟩ ⟨0,0⟩ ⟨130,-2⟩ 4) (.leaf ⟨31,-1⟩ ⟨0,0⟩ ⟨2,32⟩ 3)))
private theorem c_4 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (409600) (-901120) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (409600) (-901120) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨100,-36⟩ ⟨0,0⟩ ⟨42,143⟩ 5)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-24,-89⟩ ⟨0,0⟩ ⟨126,-20⟩ 5))) (.splitX3 (.leaf ⟨116,-12⟩ ⟨0,0⟩ ⟨8,159⟩ 3) (.leaf ⟨96,-18⟩ ⟨0,0⟩ ⟨21,134⟩ 3)))
private theorem c_6 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (442368) (-909312) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨90,-22⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-4,-77⟩ ⟨0,0⟩ ⟨104,4⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,127⟩ 5)) (.leaf ⟨1,-96⟩ ⟨0,0⟩ ⟨124,4⟩ 8))
private theorem c_7 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (442368) (-909312) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (442368) (-909312) (16384) (8192) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.leaf ⟨7,-112⟩ ⟨0,0⟩ ⟨128,-4⟩ 6)
private theorem c_9 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (442368) (-892928) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (442368) (-901120) (16384) (16384) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (425984) (-901120) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,64⟩ 3) (.leaf ⟨-13,-125⟩ ⟨0,0⟩ ⟨128,-16⟩ 3)) (.splitY3 .skip (.leaf ⟨112,-20⟩ ⟨0,0⟩ ⟨18,127⟩ 6)))
private theorem c_12 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (425984) (-901120) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (425984) (-901120) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_2 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-901120) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨9,115⟩ 6) (.leaf ⟨-9,-140⟩ ⟨0,0⟩ ⟨128,-16⟩ 5)) (.splitY3 (.leaf ⟨25,-112⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨47,-128⟩ ⟨0,0⟩ ⟨128,40⟩ 3)))
private theorem c_15 : checkTwoVarTree false (-1015808) (16384) (32768) (16384) (425984) (-868352) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,8⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 6)) (.splitX3 (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨9,116⟩ 4) (.splitY3 (.leaf ⟨13,-120⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨15,-138⟩ ⟨0,0⟩ ⟨128,-4⟩ 2))))
private theorem c_16 : checkTwoVarTree false (-1015808) (49152) (32768) (16384) (425984) (-868352) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (425984) (-868352) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨120,-2⟩ ⟨0,0⟩ ⟨10,115⟩ 3) (.leaf ⟨98,-6⟩ ⟨0,0⟩ ⟨9,80⟩ 2)) (.splitY3 (.leaf ⟨6,-60⟩ ⟨0,0⟩ ⟨64,-1⟩ 4) (.leaf ⟨-7,-72⟩ ⟨0,0⟩ ⟨64,-18⟩ 3)))
private theorem c_18 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (425984) (-868352) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (425984) (-868352) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨88,-32⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨96,24⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitX3 (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨9,116⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,108⟩ 4)) (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨3,38⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,109⟩ 5))))
private theorem c_20 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (425984) (-868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨3,38⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,109⟩ 7)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨88,-20⟩ ⟨-1,-1⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,110⟩ 6) (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨0,0⟩ 4))))))
private theorem c_21 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (425984) (-868352) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (425984) (-868352) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.leaf ⟨96,-10⟩ ⟨0,0⟩ ⟨7,77⟩ 7) (.splitY3 (.leaf ⟨-1,-34⟩ ⟨0,0⟩ ⟨32,-6⟩ 3) (.leaf ⟨72,-8⟩ ⟨0,0⟩ ⟨17,58⟩ 3)))
private theorem c_23 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (425984) (-868352) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (425984) (-868352) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-868352) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_14 t_25
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-884736) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_14 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-3,-9⟩ ⟨1,-1⟩ ⟨204,-56⟩ 5) (.leaf ⟨-2,-7⟩ ⟨1,-1⟩ ⟨190,-56⟩ 5)) (.leaf ⟨14,-53⟩ ⟨0,-1⟩ ⟨218,-12⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨-3,-17⟩ ⟨1,-1⟩ ⟨196,-48⟩ 6) (.leaf ⟨4,-39⟩ ⟨0,0⟩ ⟨68,4⟩ 4)) (.splitX3 (.leaf ⟨-10,-77⟩ ⟨0,0⟩ ⟨120,-10⟩ 3) .skip)))
private theorem c_27 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (475136) (-909312) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨3,-92⟩ ⟨0,0⟩ ⟨136,-8⟩ 3) (.leaf ⟨0,-77⟩ ⟨0,0⟩ ⟨120,-4⟩ 3)) (.splitX3 (.leaf ⟨54,16⟩ ⟨0,0⟩ ⟨-23,76⟩ 3) (.leaf ⟨9,-77⟩ ⟨0,0⟩ ⟨120,8⟩ 3)))
private theorem c_28 : checkTwoVarTree false (-1015808) (16384) (32768) (16384) (475136) (-892928) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,-91⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨1,-46⟩ ⟨0,0⟩ ⟨72,-8⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨116,28⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨11,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨24,4⟩ ⟨0,0⟩ ⟨-5,35⟩ 3)))) (.splitX3 (.leaf ⟨98,10⟩ ⟨0,0⟩ ⟨-13,132⟩ 3) (.leaf ⟨44,20⟩ ⟨0,0⟩ ⟨-31,62⟩ 3)))
private theorem c_29 : checkTwoVarTree false (-1015808) (49152) (32768) (16384) (475136) (-892928) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (475136) (-892928) (16384) (8192) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_27 t_30
private theorem c_31 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (475136) (-901120) (16384) (16384) t_31 = true := combine_splitY3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-7⟩ ⟨1,-1⟩ ⟨192,-56⟩ 6) (.leaf ⟨1,-2⟩ ⟨1,-1⟩ ⟨218,-56⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-7⟩ ⟨1,-1⟩ ⟨192,-48⟩ 3) (.leaf ⟨13,-63⟩ ⟨0,0⟩ ⟨120,8⟩ 3)) (.leaf ⟨0,-7⟩ ⟨1,-1⟩ ⟨194,-56⟩ 7)) .skip))
private theorem c_32 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (507904) (-909312) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,32⟩ ⟨0,0⟩ ⟨-49,165⟩ 3) (.leaf ⟨13,-71⟩ ⟨0,0⟩ ⟨132,18⟩ 4)) (.splitX3 (.leaf ⟨16,-53⟩ ⟨0,-1⟩ ⟨218,-24⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨17,-89⟩ ⟨0,0⟩ ⟨156,2⟩ 4) (.leaf ⟨-3,-78⟩ ⟨0,0⟩ ⟨136,-8⟩ 4)) (.splitX3 (.leaf ⟨16,-55⟩ ⟨0,-1⟩ ⟨218,-20⟩ 2) .skip)))
private theorem c_33 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (507904) (-892928) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (507904) (-901120) (16384) (16384) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (491520) (-901120) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (491520) (-901120) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (491520) (-901120) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,125⟩ 4) (.leaf ⟨108,-8⟩ ⟨0,0⟩ ⟨25,118⟩ 4))
private theorem c_38 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (475136) (-868352) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨11,-92⟩ ⟨0,0⟩ ⟨136,12⟩ 3) (.leaf ⟨0,-85⟩ ⟨0,0⟩ ⟨132,4⟩ 3)) (.splitX3 (.leaf ⟨-3,-46⟩ ⟨0,0⟩ ⟨68,-10⟩ 3) (.leaf ⟨-7,-79⟩ ⟨0,0⟩ ⟨122,-8⟩ 3)))
private theorem c_39 : checkTwoVarTree false (-1015808) (16384) (32768) (16384) (507904) (-876544) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,-92⟩ ⟨0,0⟩ ⟨128,2⟩ 3) (.leaf ⟨1,-46⟩ ⟨0,0⟩ ⟨69,2⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,36⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨7,-91⟩ ⟨0,0⟩ ⟨128,2⟩ 3) (.leaf ⟨0,-97⟩ ⟨0,0⟩ ⟨142,0⟩ 3)))) (.splitX3 (.leaf ⟨48,8⟩ ⟨0,0⟩ ⟨-9,67⟩ 3) (.leaf ⟨3,-84⟩ ⟨0,0⟩ ⟨122,6⟩ 3)))
private theorem c_40 : checkTwoVarTree false (-1015808) (49152) (32768) (16384) (507904) (-876544) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (507904) (-876544) (16384) (8192) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-18,127⟩ 3)
private theorem c_42 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (507904) (-860160) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (507904) (-868352) (16384) (16384) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_38 t_43
private theorem c_44 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (491520) (-868352) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-12,63⟩ 3) (.leaf ⟨128,-40⟩ ⟨0,0⟩ ⟨59,133⟩ 4)) (.splitY3 .skip (.leaf ⟨3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_45 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (491520) (-868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (491520) (-868352) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_37 t_46
private theorem c_47 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (491520) (-884736) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_37 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-13,-93⟩ ⟨0,0⟩ ⟨142,-14⟩ 3) (.leaf ⟨6,-77⟩ ⟨0,0⟩ ⟨128,6⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨9,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨9,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitX3 (.leaf ⟨-3,-86⟩ ⟨0,0⟩ ⟨130,-8⟩ 3) (.leaf ⟨8,-77⟩ ⟨0,0⟩ ⟨128,2⟩ 3)))) (.splitX3 (.leaf ⟨96,10⟩ ⟨0,0⟩ ⟨-27,138⟩ 3) (.leaf ⟨9,-77⟩ ⟨0,0⟩ ⟨128,4⟩ 4)))
private theorem c_48 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (475136) (-909312) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨118,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨-3,-92⟩ ⟨0,0⟩ ⟨136,-8⟩ 3) (.leaf ⟨10,-77⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨1,-92⟩ ⟨0,0⟩ ⟨132,4⟩ 3) (.leaf ⟨-3,-77⟩ ⟨0,0⟩ ⟨120,-8⟩ 3))))
private theorem c_49 : checkTwoVarTree false (-1032192) (106496) (16384) (8192) (475136) (-909312) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨-23,-91⟩ ⟨0,0⟩ ⟨128,-26⟩ 3) (.leaf ⟨-1,-31⟩ ⟨0,0⟩ ⟨48,-4⟩ 3)))
private theorem c_50 : checkTwoVarTree false (-1032192) (122880) (16384) (8192) (475136) (-909312) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (475136) (-909312) (16384) (8192) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨-4,-91⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) (.leaf ⟨96,18⟩ ⟨0,0⟩ ⟨-37,139⟩ 3))
private theorem c_52 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (475136) (-909312) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (475136) (-909312) (16384) (8192) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_48 t_53
private theorem c_54 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (475136) (-909312) (16384) (8192) t_54 = true := combine_splitY2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-18⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨23,-90⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨-2,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨2,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨126,-8⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-34,123⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-34,123⟩ 4))))
private theorem c_55 : checkTwoVarTree false (-1032192) (81920) (16384) (16384) (475136) (-892928) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨0,63⟩ 3) (.leaf ⟨112,18⟩ ⟨0,0⟩ ⟨-21,156⟩ 3))
private theorem c_56 : checkTwoVarTree false (-999424) (81920) (16384) (16384) (475136) (-892928) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (475136) (-892928) (16384) (8192) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨82,-28⟩ ⟨-1,-1⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-34,123⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-35,123⟩ 4)) (.leaf ⟨112,10⟩ ⟨0,0⟩ ⟨-13,140⟩ 7))
private theorem c_58 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (475136) (-892928) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (475136) (-892928) (16384) (8192) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_54 t_59
private theorem c_60 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (475136) (-901120) (16384) (16384) t_60 = true := combine_splitY3 (by decide) c_54 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,-63⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨13,-62⟩ ⟨0,0⟩ ⟨112,10⟩ 3)) (.leaf ⟨1,-64⟩ ⟨0,0⟩ ⟨128,-18⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,-77⟩ ⟨0,0⟩ ⟨136,8⟩ 5) (.leaf ⟨17,-64⟩ ⟨0,0⟩ ⟨124,18⟩ 3)) .skip))
private theorem c_61 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (507904) (-909312) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-10,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX3 (.leaf ⟨3,-54⟩ ⟨0,0⟩ ⟨88,-8⟩ 3) (.leaf ⟨104,18⟩ ⟨0,0⟩ ⟨-36,169⟩ 3))) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,10⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,1⟩ ⟨112,20⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨3,-54⟩ ⟨0,0⟩ ⟨80,6⟩ 3) (.leaf ⟨-5,-78⟩ ⟨0,0⟩ ⟨128,-8⟩ 3))))
private theorem c_62 : checkTwoVarTree false (-1032192) (81920) (16384) (16384) (507904) (-892928) (16384) (8192) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.leaf ⟨96,16⟩ ⟨0,0⟩ ⟨-28,141⟩ 3) (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨-6,77⟩ 4))
private theorem c_63 : checkTwoVarTree false (-999424) (81920) (16384) (16384) (507904) (-892928) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (507904) (-892928) (16384) (8192) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,26⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨118,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-14,-87⟩ ⟨0,0⟩ ⟨124,-12⟩ 3) (.leaf ⟨-9,-77⟩ ⟨0,0⟩ ⟨120,-8⟩ 3))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,12⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨-6,-91⟩ ⟨0,0⟩ ⟨128,-6⟩ 3) (.leaf ⟨-5,-77⟩ ⟨0,0⟩ ⟨120,-6⟩ 3))))
private theorem c_65 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (507904) (-892928) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.leaf ⟨96,16⟩ ⟨0,0⟩ ⟨-16,141⟩ 3) (.leaf ⟨-4,-77⟩ ⟨0,0⟩ ⟨120,-4⟩ 4))
private theorem c_66 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (507904) (-892928) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (507904) (-892928) (16384) (8192) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (507904) (-892928) (16384) (8192) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY3 t_61 t_68
private theorem c_69 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (507904) (-901120) (16384) (16384) t_69 = true := combine_splitY3 (by decide) c_61 c_68
private def t_70 : TwoVarTree := .splitX3 t_60 t_69
private theorem c_70 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (491520) (-901120) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_60 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨94,-18⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨118,-18⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-24⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-23,126⟩ 5) (.leaf ⟨-1,1⟩ ⟨114,14⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-12,63⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,24⟩ ⟨0,0⟩ 3)))))
private theorem c_71 : checkTwoVarTree false (-1032192) (73728) (16384) (8192) (491520) (-868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.leaf ⟨-1,1⟩ ⟨92,-10⟩ ⟨-1,-1⟩ 5) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-8⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-9,-97⟩ ⟨0,0⟩ ⟨130,-10⟩ 6) (.leaf ⟨-1,1⟩ ⟨112,-28⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-5,-112⟩ ⟨0,0⟩ ⟨148,-4⟩ 6) (.leaf ⟨-1,1⟩ ⟨118,-8⟩ ⟨0,0⟩ 3)))))
private theorem c_72 : checkTwoVarTree false (-1032192) (90112) (16384) (8192) (491520) (-868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-1032192) (81920) (16384) (16384) (491520) (-868352) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨108,-12⟩ ⟨0,0⟩ ⟨25,125⟩ 4) (.leaf ⟨124,-10⟩ ⟨0,0⟩ ⟨25,126⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨114,14⟩ ⟨0,0⟩ ⟨-15,150⟩ 3) (.leaf ⟨0,-91⟩ ⟨0,0⟩ ⟨124,4⟩ 3)) (.leaf ⟨7,-112⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_74 : checkTwoVarTree false (-999424) (81920) (16384) (16384) (491520) (-868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (491520) (-868352) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨96,-8⟩ ⟨-1,-1⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨110,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨112,4⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨90,-20⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨116,6⟩ ⟨0,0⟩ 5))))
private theorem c_76 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (491520) (-868352) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨38,-2⟩ ⟨0,0⟩ ⟨7,42⟩ 4) (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨12,63⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-23,126⟩ 4) (.leaf ⟨116,28⟩ ⟨0,0⟩ ⟨-18,127⟩ 3)))
private theorem c_77 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (491520) (-868352) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (491520) (-868352) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (491520) (-868352) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitY3 t_70 t_79
private theorem c_80 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (491520) (-884736) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_70 c_79
private def t_81 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨26,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-9,-134⟩ ⟨0,0⟩ ⟨128,-24⟩ 3)) (.splitY3 .skip (.leaf ⟨108,34⟩ ⟨0,0⟩ ⟨-27,119⟩ 6))))
private theorem c_81 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (491520) (-884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (491520) (-884736) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_47 t_82
private theorem c_83 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-884736) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_47 c_82
private def t_84 : TwoVarTree := .splitX3 t_26 t_83
private theorem c_84 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (458752) (-884736) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_26 c_83
private def t_85 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_85 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-819200) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨106,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨88,-18⟩ ⟨-1,-1⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,8⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree false (-1032192) (16384) (16384) (16384) (491520) (-835584) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.leaf ⟨12,-73⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨18,123⟩ 3) (.leaf ⟨27,-135⟩ ⟨0,0⟩ ⟨128,-6⟩ 3)))
private theorem c_87 : checkTwoVarTree false (-999424) (16384) (16384) (16384) (491520) (-835584) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-1015808) (16384) (32768) (16384) (491520) (-835584) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 2) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,12⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-20⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,1⟩ ⟨94,-10⟩ ⟨-1,-1⟩ 4)) (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨15,91⟩ 4) (.splitY3 (.leaf ⟨126,-20⟩ ⟨0,0⟩ ⟨41,124⟩ 3) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨30,111⟩ 2))))
private theorem c_89 : checkTwoVarTree false (-1015808) (49152) (32768) (16384) (491520) (-835584) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (491520) (-835584) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,75⟩ 2) (.splitY3 (.leaf ⟨132,-14⟩ ⟨0,0⟩ ⟨34,131⟩ 3) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨31,111⟩ 3)))
private theorem c_91 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (491520) (-835584) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (491520) (-835584) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.leaf ⟨-1,1⟩ ⟨96,-10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨94,-18⟩ ⟨-1,-1⟩ 3))
private theorem c_93 : checkTwoVarTree false (-1032192) (81920) (16384) (16384) (491520) (-835584) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨114,-6⟩ ⟨0,0⟩ ⟨15,91⟩ 4) (.splitY3 (.leaf ⟨3,-16⟩ ⟨0,0⟩ ⟨16,0⟩ 3) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨31,112⟩ 2))) (.splitX3 (.leaf ⟨98,-6⟩ ⟨0,0⟩ ⟨15,75⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨11,-32⟩ ⟨0,0⟩ ⟨32,4⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-20⟩ ⟨0,0⟩ 4)))))
private theorem c_94 : checkTwoVarTree false (-999424) (81920) (16384) (16384) (491520) (-835584) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (491520) (-835584) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_96 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (491520) (-835584) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨15,76⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨116,-10⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨24,-135⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) (.leaf ⟨-1,1⟩ ⟨110,-8⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨94,-2⟩ ⟨-1,-1⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,2⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-14⟩ ⟨0,0⟩ ⟨28,107⟩ 6))))
private theorem c_97 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (491520) (-835584) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (491520) (-835584) (32768) (16384) t_98 = true := combine_splitX2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY2 t_95 t_98
private theorem c_99 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (491520) (-835584) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitX3 (.leaf ⟨26,-1⟩ ⟨0,0⟩ ⟨4,19⟩ 7) (.splitY3 (.leaf ⟨31,-64⟩ ⟨0,0⟩ ⟨64,16⟩ 3) (.leaf ⟨29,-135⟩ ⟨0,0⟩ ⟨112,-4⟩ 3)))
private theorem c_100 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (491520) (-835584) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (491520) (-835584) (32768) (16384) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY2 t_92 t_101
private theorem c_102 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-835584) (32768) (16384) t_102 = true := combine_splitY2 (by decide) c_92 c_101
private def t_103 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_103 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-802816) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-819200) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_85 t_104
private theorem c_105 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (458752) (-819200) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_85 c_104
private def t_106 : TwoVarTree := .splitY3 t_84 t_105
private theorem c_106 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (458752) (-851968) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_84 c_105
private def t_107 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))))
private theorem c_107 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (458752) (-851968) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (458752) (-851968) (65536) (65536) t_108 = true := combine_splitX2 (by decide) c_106 c_107

def s2_tree_22 : TwoVarTree := t_108
theorem s2_cert_22 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (458752) (-851968) (65536) (65536) s2_tree_22 = true := c_108

end DualSmale
