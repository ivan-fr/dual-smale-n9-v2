import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (294912) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-32⟩ ⟨0,0⟩ 4) .skip)) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (294912) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨136,8⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-14⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_2 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (294912) (-999424) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨158,-40⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,-20⟩ ⟨0,0⟩ 4) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨122,-16⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,-16⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_3 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (294912) (-999424) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (294912) (-999424) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (294912) (-999424) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (294912) (-999424) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (294912) (-999424) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (294912) (-1015808) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3) .skip) .skip)) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨152,-32⟩ ⟨0,0⟩ 4)) .skip)) .skip)))
private theorem c_9 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (360448) (-1015808) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (327680) (-1015808) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,30⟩ ⟨0,0⟩ 4) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨118,-48⟩ ⟨-1,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-6⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_11 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (278528) (-966656) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨108,28⟩ ⟨0,0⟩ 4)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,14⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,10⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨108,-4⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_12 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (311296) (-966656) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (294912) (-966656) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,25⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,22⟩ 2)))
private theorem c_14 : checkTwoVarTree false (-901120) (409600) (16384) (16384) (294912) (-933888) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-4,25⟩ 2) (.leaf ⟨40,-180⟩ ⟨-1,0⟩ ⟨160,16⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨-4,13⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,24⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨96,-34⟩ ⟨0,0⟩ 4)) (.leaf ⟨28,-161⟩ ⟨-1,0⟩ ⟨166,2⟩ 6))))
private theorem c_15 : checkTwoVarTree false (-868352) (409600) (16384) (16384) (294912) (-933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (294912) (-933888) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (294912) (-950272) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-26⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨108,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨108,-18⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,10⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨108,-18⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_18 : checkTwoVarTree false (-901120) (434176) (16384) (8192) (294912) (-950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨116,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-22⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨134,42⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨130,-2⟩ ⟨0,0⟩ 6)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_19 : checkTwoVarTree false (-901120) (450560) (16384) (8192) (294912) (-950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (294912) (-950272) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,67⟩ 3)) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨130,-2⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨144,48⟩ ⟨0,0⟩ 3))) .skip)) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨128,6⟩ ⟨0,0⟩ 3)) .skip)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_21 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (294912) (-950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (294912) (-950272) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (294912) (-950272) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨168,-24⟩ ⟨0,1⟩ ⟨-4,5⟩ 2) (.leaf ⟨192,-70⟩ ⟨0,1⟩ ⟨0,1⟩ 3)))
private theorem c_24 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (294912) (-950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (294912) (-950272) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨136,-8⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨118,-4⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_26 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (294912) (-950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨128,6⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨132,4⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,2⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨132,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨128,66⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨150,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 2))
private theorem c_27 : checkTwoVarTree false (-868352) (466944) (16384) (8192) (294912) (-950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨110,-10⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,38⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨126,16⟩ ⟨-1,0⟩ 8)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_28 : checkTwoVarTree false (-868352) (483328) (16384) (8192) (294912) (-950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (294912) (-950272) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (294912) (-950272) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨166,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (294912) (-950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-34⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,32⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (294912) (-950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨136,-24⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨134,48⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_33 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (294912) (-950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (294912) (-950272) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (294912) (-950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (294912) (-950272) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨158,-12⟩ ⟨0,1⟩ ⟨-6,8⟩ 3)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,64⟩ 3)) .skip))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨188,-28⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))
private theorem c_37 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (294912) (-950272) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (294912) (-950272) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_25 t_38
private theorem c_39 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (294912) (-950272) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_25 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨116,12⟩ ⟨0,0⟩ 3)) .skip)) .skip)) (.splitY2 (.leaf ⟨43,-158⟩ ⟨-1,0⟩ ⟨176,32⟩ 3) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-34⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨136,12⟩ ⟨0,0⟩ 5))) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨-17,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,22⟩ ⟨0,0⟩ 3) .skip)) .skip)))) .skip)
private theorem c_40 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (360448) (-966656) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨106,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨100,20⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨128,-56⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨104,20⟩ ⟨0,0⟩ 3)))))
private theorem c_41 : checkTwoVarTree false (-901120) (401408) (16384) (8192) (360448) (-933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,-12⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,12⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨108,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨102,-10⟩ ⟨0,0⟩ 4))))
private theorem c_42 : checkTwoVarTree false (-901120) (417792) (16384) (8192) (360448) (-933888) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-901120) (409600) (16384) (16384) (360448) (-933888) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨110,-2⟩ ⟨0,0⟩ ⟨-5,74⟩ 2)) .skip)
private theorem c_44 : checkTwoVarTree false (-868352) (409600) (16384) (16384) (360448) (-933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (360448) (-933888) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨146,20⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨136,52⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨144,48⟩ ⟨0,0⟩ 3))))
private theorem c_46 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (360448) (-933888) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,70⟩ 3) (.splitY3 .skip (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨-2,107⟩ 3))) (.splitX3 (.leaf ⟨100,-4⟩ ⟨0,0⟩ ⟨-5,70⟩ 6) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨126,44⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_47 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (360448) (-933888) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (360448) (-933888) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (360448) (-933888) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (360448) (-933888) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (360448) (-933888) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_40 t_51
private theorem c_52 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (360448) (-950272) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_40 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-8⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨118,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨128,6⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_53 : checkTwoVarTree false (-901120) (466944) (16384) (8192) (360448) (-950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_54 : checkTwoVarTree false (-901120) (483328) (16384) (8192) (360448) (-950272) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (360448) (-950272) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨-3,35⟩ 5) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨132,14⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,52⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨112,34⟩ ⟨0,0⟩ 5)))))
private theorem c_56 : checkTwoVarTree false (-868352) (466944) (16384) (8192) (360448) (-950272) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,-24⟩ ⟨0,0⟩ 6) .skip) .skip) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,35⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,-26⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨112,-2⟩ ⟨0,0⟩ 3)))))
private theorem c_57 : checkTwoVarTree false (-868352) (483328) (16384) (8192) (360448) (-950272) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (360448) (-950272) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (360448) (-950272) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨142,-32⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨144,-32⟩ ⟨0,0⟩ 3))
private theorem c_60 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (360448) (-950272) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,-4⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,32⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨126,34⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨122,32⟩ ⟨0,0⟩ 3))))
private theorem c_61 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (360448) (-950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,-16⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨112,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨120,44⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,-2⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨128,14⟩ ⟨0,0⟩ 2))))
private theorem c_62 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (360448) (-950272) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (360448) (-950272) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (360448) (-950272) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY2 t_59 t_64
private theorem c_65 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (360448) (-950272) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨186,-50⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨-2,71⟩ 3)) .skip))))
private theorem c_66 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (360448) (-950272) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (360448) (-950272) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_52 t_67
private theorem c_68 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (360448) (-950272) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_52 c_67
private def t_69 : TwoVarTree := .splitX3 t_39 t_68
private theorem c_69 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (327680) (-950272) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_39 c_68
private def t_70 : TwoVarTree := .splitY3 t_10 t_69
private theorem c_70 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (327680) (-983040) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_10 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (458752) (-1015808) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-12⟩ ⟨0,0⟩ 3) .skip) .skip)) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,32⟩ ⟨0,0⟩ 2) .skip) .skip)))) .skip))
private theorem c_72 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (425984) (-966656) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 .skip (.leaf ⟨59,-1⟩ ⟨0,0⟩ ⟨2,50⟩ 5)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,-16⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨104,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨98,14⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,-12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨128,50⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,8⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_73 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (409600) (-933888) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,16⟩ ⟨0,0⟩ 5) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) .skip)) .skip)))
private theorem c_74 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (442368) (-933888) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (425984) (-933888) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (425984) (-933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (425984) (-933888) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,22⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,10⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨136,24⟩ ⟨0,0⟩ 3))))
private theorem c_78 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (425984) (-933888) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨134,52⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨120,16⟩ ⟨0,0⟩ 4)) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨120,36⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨110,24⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_79 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (425984) (-933888) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (425984) (-933888) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_81 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (425984) (-933888) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨126,32⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨112,4⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨120,32⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨112,16⟩ ⟨0,0⟩ 5) .skip))
private theorem c_82 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (425984) (-933888) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨110,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨112,12⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨120,32⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨108,40⟩ ⟨0,0⟩ 3)))))
private theorem c_83 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (425984) (-933888) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (425984) (-933888) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_81 t_84
private theorem c_85 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (425984) (-933888) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY2 t_80 t_85
private theorem c_86 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (425984) (-933888) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_80 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨3,103⟩ 3)) .skip)) .skip)
private theorem c_87 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (425984) (-933888) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (425984) (-933888) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_77 t_88
private theorem c_89 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (425984) (-933888) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_77 c_88
private def t_90 : TwoVarTree := .splitY3 t_72 t_89
private theorem c_90 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (425984) (-950272) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_72 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (491520) (-966656) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,2⟩ ⟨0,0⟩ 4) .skip)) .skip))) .skip) .skip)
private theorem c_92 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (491520) (-933888) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨128,14⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,-28⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨112,10⟩ ⟨0,0⟩ 3) .skip) .skip)))) .skip)
private theorem c_93 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (491520) (-933888) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (491520) (-933888) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (491520) (-950272) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitX3 t_90 t_95
private theorem c_96 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (458752) (-950272) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitY3 t_71 t_96
private theorem c_97 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (458752) (-983040) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_71 c_96
private def t_98 : TwoVarTree := .splitX3 t_70 t_97
private theorem c_98 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (393216) (-983040) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_70 c_97
private def t_99 : TwoVarTree := (.splitX2 (.leaf ⟨166,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,29⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨49,1⟩ ⟨0,0⟩ ⟨0,16⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_99 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (327680) (-851968) (65536) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_100 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (327680) (-851968) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (327680) (-851968) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨104,-4⟩ ⟨0,0⟩ ⟨3,71⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,18⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨98,26⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨94,22⟩ ⟨0,0⟩ 5)))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨2,23⟩ 3))
private theorem c_102 : checkTwoVarTree false (-901120) (401408) (16384) (8192) (425984) (-884736) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨3,71⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,-16⟩ ⟨0,0⟩ 6))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_103 : checkTwoVarTree false (-901120) (417792) (16384) (8192) (425984) (-884736) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree false (-901120) (409600) (16384) (16384) (425984) (-884736) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨108,-4⟩ ⟨0,0⟩ ⟨4,71⟩ 8) (.splitY3 .skip (.leaf ⟨104,-2⟩ ⟨0,0⟩ ⟨10,71⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,47⟩ 3))
private theorem c_105 : checkTwoVarTree false (-868352) (409600) (16384) (16384) (425984) (-884736) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (425984) (-884736) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨130,54⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_107 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (425984) (-884736) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨3,72⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨108,48⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨112,48⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,47⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨3,72⟩ 4) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨120,42⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨112,4⟩ ⟨0,0⟩ 3))))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,47⟩ 3)))
private theorem c_108 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (425984) (-884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (425984) (-884736) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY2 t_106 t_109
private theorem c_110 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (425984) (-884736) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,47⟩ 5))
private theorem c_111 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (425984) (-884736) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (425984) (-884736) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_113 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (425984) (-884736) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨40,0⟩ ⟨0,0⟩ ⟨1,24⟩ 4) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨132,24⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,67⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,72⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,67⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_114 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (425984) (-884736) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (425984) (-884736) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,34⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,34⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_116 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (425984) (-884736) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (425984) (-884736) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨178,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,68⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_118 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (425984) (-884736) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (425984) (-884736) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_112 t_119
private theorem c_120 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (425984) (-884736) (32768) (32768) t_120 = true := combine_splitY2 (by decide) c_112 c_119
private def t_121 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,-12⟩ ⟨0,0⟩ 5) .skip)) .skip) (.leaf ⟨120,-18⟩ ⟨0,0⟩ ⟨17,100⟩ 6)) .skip)
private theorem c_121 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (491520) (-901120) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨12,71⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,2⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨102,-56⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨80,-16⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,71⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨108,40⟩ ⟨0,0⟩ 5)))) (.splitX3 (.leaf ⟨118,-2⟩ ⟨0,0⟩ ⟨12,71⟩ 6) .skip))
private theorem c_122 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (491520) (-868352) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (491520) (-884736) (32768) (32768) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,4⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨-1,0⟩ ⟨88,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨112,48⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨92,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨120,48⟩ ⟨0,0⟩ 3)) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,66⟩ 4)))
private theorem c_124 : checkTwoVarTree false (-901120) (434176) (16384) (8192) (491520) (-884736) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,16⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,-2⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,66⟩ 3)))
private theorem c_125 : checkTwoVarTree false (-901120) (450560) (16384) (8192) (491520) (-884736) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (491520) (-884736) (32768) (32768) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨17,101⟩ 4)) .skip) (.splitY2 (.splitX3 (.leaf ⟨120,-6⟩ ⟨0,0⟩ ⟨12,71⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨8,33⟩ 4)) (.splitX3 (.leaf ⟨63,-1⟩ ⟨0,0⟩ ⟨6,36⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,66⟩ 3))))
private theorem c_127 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (491520) (-884736) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (491520) (-884736) (32768) (32768) t_128 = true := combine_splitX2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitY2 t_123 t_128
private theorem c_129 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (491520) (-884736) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_123 c_128
private def t_130 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨13,72⟩ 7)) .skip))
private theorem c_130 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (491520) (-884736) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX2 t_129 t_130
private theorem c_131 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (491520) (-884736) (32768) (32768) t_131 = true := combine_splitX2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,-10⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨116,18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨120,16⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_132 : checkTwoVarTree false (-901120) (466944) (16384) (8192) (491520) (-884736) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨136,40⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨120,24⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_133 : checkTwoVarTree false (-901120) (483328) (16384) (8192) (491520) (-884736) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY2 t_132 t_133
private theorem c_134 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (491520) (-884736) (32768) (32768) t_134 = true := combine_splitY2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨122,34⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨124,28⟩ ⟨0,0⟩ 2))) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨108,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨110,24⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨72,-6⟩ ⟨0,0⟩ ⟨8,51⟩ 3)))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,94⟩ 7)))
private theorem c_135 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (491520) (-901120) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨3,18⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,66⟩ 3)) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨3,18⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 4)))
private theorem c_136 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (491520) (-868352) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitY3 t_135 t_136
private theorem c_137 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (491520) (-884736) (32768) (32768) t_137 = true := combine_splitY3 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitX2 t_134 t_137
private theorem c_138 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (491520) (-884736) (32768) (32768) t_138 = true := combine_splitX2 (by decide) c_134 c_137
private def t_139 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨124,32⟩ ⟨0,0⟩ 2))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_139 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (491520) (-884736) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨112,16⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨104,32⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨112,-12⟩ ⟨-1,1⟩ 3)))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,-50⟩ ⟨-1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨104,-52⟩ ⟨-1,1⟩ 8)) .skip)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨128,10⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 4)))
private theorem c_140 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (491520) (-884736) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨120,32⟩ ⟨0,0⟩ 2) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,-40⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨-1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-4⟩ ⟨-1,1⟩ 5) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨110,-32⟩ ⟨-1,1⟩ 3))))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 4)))
private theorem c_141 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (491520) (-884736) (32768) (32768) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .splitY2 t_140 t_141
private theorem c_142 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (491520) (-884736) (32768) (32768) t_142 = true := combine_splitY2 (by decide) c_140 c_141
private def t_143 : TwoVarTree := .splitX2 t_139 t_142
private theorem c_143 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (491520) (-884736) (32768) (32768) t_143 = true := combine_splitX2 (by decide) c_139 c_142
private def t_144 : TwoVarTree := .splitY2 t_138 t_143
private theorem c_144 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (491520) (-884736) (32768) (32768) t_144 = true := combine_splitY2 (by decide) c_138 c_143
private def t_145 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨102,-2⟩ ⟨0,0⟩ ⟨10,67⟩ 3)) .skip)) .skip) (.splitX3 (.leaf ⟨140,-2⟩ ⟨0,0⟩ ⟨12,73⟩ 7) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 4) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 5) .skip))))
private theorem c_145 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (491520) (-884736) (32768) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX2 t_144 t_145
private theorem c_146 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (491520) (-884736) (32768) (32768) t_146 = true := combine_splitX2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitY2 t_131 t_146
private theorem c_147 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (491520) (-884736) (32768) (32768) t_147 = true := combine_splitY2 (by decide) c_131 c_146
private def t_148 : TwoVarTree := .splitX3 t_120 t_147
private theorem c_148 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (458752) (-884736) (65536) (32768) t_148 = true := combine_splitX3 (by decide) c_120 c_147
private def t_149 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨68,2⟩ ⟨0,0⟩ ⟨2,15⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_149 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (458752) (-819200) (65536) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitY3 t_148 t_149
private theorem c_150 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (458752) (-851968) (65536) (65536) t_150 = true := combine_splitY3 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitX3 t_101 t_150
private theorem c_151 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (393216) (-851968) (131072) (65536) t_151 = true := combine_splitX3 (by decide) c_101 c_150
private def t_152 : TwoVarTree := .splitY3 t_98 t_151
private theorem c_152 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (393216) (-917504) (131072) (131072) t_152 = true := combine_splitY3 (by decide) c_98 c_151

def s2_tree_29 : TwoVarTree := t_152
theorem s2_cert_29 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (393216) (-917504) (131072) (131072) s2_tree_29 = true := c_152

end DualSmale
