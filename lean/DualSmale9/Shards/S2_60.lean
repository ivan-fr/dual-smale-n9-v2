import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree false (-884736) (606208) (32768) (16384) (327680) (-1015808) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 2))) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree false (-884736) (606208) (32768) (16384) (327680) (-950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-884736) (606208) (32768) (16384) (327680) (-983040) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree false (-884736) (638976) (32768) (16384) (327680) (-983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (327680) (-983040) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,-34⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨128,32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨122,34⟩ ⟨0,0⟩ 3)))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,-16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,20⟩ ⟨-1,0⟩ 3)))))
private theorem c_5 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (294912) (-1015808) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX3 (.splitY3 .skip (.leaf ⟨134,-6⟩ ⟨0,1⟩ ⟨0,0⟩ 7)) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨118,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨124,40⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,-28⟩ ⟨-1,1⟩ 3)) .skip))))
private theorem c_6 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (294912) (-1015808) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (294912) (-1015808) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,-28⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨112,20⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 4)))) .skip)
private theorem c_8 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (360448) (-1015808) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (327680) (-1015808) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (294912) (-950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨134,-40⟩ ⟨-1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨118,16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨-1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3)))
private theorem c_11 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (360448) (-950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨-1,1⟩ 4)) (.splitY3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨122,-32⟩ ⟨-1,1⟩ 3)))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨-1,1⟩ 4)) .skip)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,73⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,34⟩ 3)))
private theorem c_12 : checkTwoVarTree false (-802816) (598016) (16384) (8192) (360448) (-950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,-32⟩ ⟨-1,1⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,2⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨122,-24⟩ ⟨-1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨-1,1⟩ 3) .skip)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,73⟩ 4) (.leaf ⟨0,0⟩ ⟨126,24⟩ ⟨-1,0⟩ 6)))
private theorem c_13 : checkTwoVarTree false (-802816) (614400) (16384) (8192) (360448) (-950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (360448) (-950272) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (360448) (-950272) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX3 t_10 t_15
private theorem c_16 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (327680) (-950272) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY3 t_9 t_16
private theorem c_17 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (327680) (-983040) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_9 c_16
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3))
private theorem c_18 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (294912) (-1015808) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨186,42⟩ ⟨-1,0⟩ 2) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-1,1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨98,36⟩ ⟨-1,0⟩ 3) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨126,32⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨110,32⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,32⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,32⟩ ⟨-1,0⟩ 3)))))
private theorem c_19 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (294912) (-1015808) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (294912) (-1015808) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨106,24⟩ ⟨-1,0⟩ 3) .skip) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨122,32⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))))
private theorem c_21 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (360448) (-1015808) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (327680) (-1015808) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_23 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (294912) (-950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 4))
private theorem c_24 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (360448) (-950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨116,32⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨102,32⟩ ⟨-1,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨118,24⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨138,-32⟩ ⟨-1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨-1,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨136,40⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨140,32⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨192,52⟩ ⟨-1,0⟩ 3)))
private theorem c_25 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (360448) (-950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (360448) (-950272) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (327680) (-950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY3 t_22 t_27
private theorem c_28 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (327680) (-983040) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY2 t_17 t_28
private theorem c_29 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (327680) (-983040) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_17 c_28
private def t_30 : TwoVarTree := .splitX2 t_4 t_29
private theorem c_30 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (327680) (-983040) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_4 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))) .skip)
private theorem c_31 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (458752) (-983040) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (458752) (-1015808) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,8⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,-12⟩ ⟨-1,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6))
private theorem c_33 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (425984) (-950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,-18⟩ ⟨-1,1⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨130,-22⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,-22⟩ ⟨-1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-40⟩ ⟨-1,1⟩ 6) .skip)))
private theorem c_34 : checkTwoVarTree false (-802816) (598016) (16384) (8192) (425984) (-950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-10⟩ ⟨-1,1⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-32⟩ ⟨-1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,16⟩ ⟨-1,0⟩ 8))))
private theorem c_35 : checkTwoVarTree false (-802816) (614400) (16384) (8192) (425984) (-950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (425984) (-950272) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (425984) (-950272) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨110,16⟩ ⟨-1,0⟩ 3) .skip) .skip))))
private theorem c_38 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (491520) (-950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (458752) (-950272) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_32 t_39
private theorem c_40 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (458752) (-983040) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (458752) (-1015808) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 8)
private theorem c_42 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (425984) (-950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,24⟩ ⟨-1,0⟩ 3) .skip) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨134,32⟩ ⟨-1,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨134,24⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,2⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-2⟩ ⟨-1,0⟩ 5))))
private theorem c_43 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (425984) (-950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (425984) (-950272) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨-1,0⟩ 3)) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨-1,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) .skip)))))
private theorem c_45 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (491520) (-950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (458752) (-950272) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_41 t_46
private theorem c_47 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (458752) (-983040) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitY2 t_40 t_47
private theorem c_48 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (458752) (-983040) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_40 c_47
private def t_49 : TwoVarTree := .splitX2 t_31 t_48
private theorem c_49 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (458752) (-983040) (65536) (65536) t_49 = true := combine_splitX2 (by decide) c_31 c_48
private def t_50 : TwoVarTree := .splitX3 t_30 t_49
private theorem c_50 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (393216) (-983040) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_30 c_49
private def t_51 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_51 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (327680) (-851968) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_52 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (458752) (-851968) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨132,16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,20⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,27⟩ 2))))
private theorem c_53 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (425984) (-884736) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,26⟩ ⟨-1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))
private theorem c_54 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (491520) (-884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,65⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨100,6⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨104,18⟩ ⟨-1,0⟩ 3)) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,12⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨-1,0⟩ 5))))
private theorem c_55 : checkTwoVarTree false (-802816) (598016) (16384) (8192) (491520) (-884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,65⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨102,6⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨-1,0⟩ 3))))
private theorem c_56 : checkTwoVarTree false (-802816) (614400) (16384) (8192) (491520) (-884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (491520) (-884736) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (491520) (-884736) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitX3 t_53 t_58
private theorem c_59 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (458752) (-884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_60 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (458752) (-819200) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (458752) (-851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_62 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (425984) (-884736) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))
private theorem c_63 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (491520) (-884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,65⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨100,-24⟩ ⟨-1,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,-20⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))
private theorem c_64 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (491520) (-884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (491520) (-884736) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (458752) (-884736) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_67 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (458752) (-819200) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (458752) (-851968) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_61 t_68
private theorem c_69 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (458752) (-851968) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := .splitX2 t_52 t_69
private theorem c_70 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (458752) (-851968) (65536) (65536) t_70 = true := combine_splitX2 (by decide) c_52 c_69
private def t_71 : TwoVarTree := .splitX3 t_51 t_70
private theorem c_71 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (393216) (-851968) (131072) (65536) t_71 = true := combine_splitX3 (by decide) c_51 c_70
private def t_72 : TwoVarTree := .splitY3 t_50 t_71
private theorem c_72 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (393216) (-917504) (131072) (131072) t_72 = true := combine_splitY3 (by decide) c_50 c_71

def s2_tree_60 : TwoVarTree := t_72
theorem s2_cert_60 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (393216) (-917504) (131072) (131072) s2_tree_60 = true := c_72

end DualSmale
