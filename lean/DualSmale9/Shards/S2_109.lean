import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,91⟩ ⟨132,-2⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,45⟩ ⟨64,-8⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-8,93⟩ ⟨128,10⟩ ⟨0,0⟩ 5))
private theorem c_0 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨-5,89⟩ ⟨128,2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 3)))) (.splitY2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨194,12⟩ ⟨1,1⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨12,79⟩ ⟨130,-12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,6⟩ ⟨190,40⟩ ⟨1,1⟩ 3))))) (.leaf ⟨44,-12⟩ ⟨-17,-64⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-3,22⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨172,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨9,76⟩ ⟨118,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,6⟩ ⟨190,32⟩ ⟨1,1⟩ 3))) (.leaf ⟨98,10⟩ ⟨17,-160⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨168,32⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 3))) (.leaf ⟨0,33⟩ ⟨56,-2⟩ ⟨0,0⟩ 3))
private theorem c_4 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-20,87⟩ ⟨126,12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-15,88⟩ ⟨130,6⟩ ⟨0,0⟩ 3))) (.leaf ⟨-11,46⟩ ⟨74,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨-4,45⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-11,80⟩ ⟨128,12⟩ ⟨0,0⟩ 3))
private theorem c_7 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-23,98⟩ ⟨150,18⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,4⟩ ⟨176,48⟩ ⟨1,1⟩ 4))) (.leaf ⟨-17,41⟩ ⟨68,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨-7,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,66⟩ ⟨112,-16⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-3,64⟩ ⟨112,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨-15,65⟩ ⟨126,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,7⟩ ⟨140,-52⟩ ⟨1,0⟩ 8)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨188,64⟩ ⟨1,1⟩ 6)) (.leaf ⟨0,2⟩ ⟨142,-40⟩ ⟨1,0⟩ 4)))
private theorem c_10 : checkTwoVarTree false (442368) (942080) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (442368) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX2 (.leaf ⟨94,-12⟩ ⟨-7,-152⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,73⟩ ⟨136,20⟩ ⟨0,0⟩ 3))
private theorem c_13 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-983040) (-98304) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨-4,14⟩ ⟨192,56⟩ ⟨1,1⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨9,36⟩ ⟨216,34⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨0,10⟩ ⟨184,56⟩ ⟨1,1⟩ 4)))) (.leaf ⟨-7,56⟩ ⟨88,16⟩ ⟨0,0⟩ 4))
private theorem c_15 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,10⟩ ⟨192,48⟩ ⟨1,1⟩ 4) (.leaf ⟨-1,5⟩ ⟨192,56⟩ ⟨1,1⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨196,48⟩ ⟨1,1⟩ 4) (.leaf ⟨7,62⟩ ⟨100,-20⟩ ⟨0,0⟩ 3)))) (.leaf ⟨3,32⟩ ⟨52,-6⟩ ⟨0,0⟩ 3))
private theorem c_16 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (409600) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨196,28⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,56⟩ ⟨1,1⟩ 3))) (.leaf ⟨4,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,39⟩ ⟨204,10⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 6)) (.splitY2 (.leaf ⟨-3,6⟩ ⟨192,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨110,-24⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,8⟩ ⟨132,-4⟩ ⟨1,0⟩ 4))
private theorem c_19 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (409600) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree false (409600) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-8,43⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,5⟩ ⟨186,48⟩ ⟨1,1⟩ 6)) (.splitY2 (.leaf ⟨-3,45⟩ ⟨72,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,7⟩ ⟨192,64⟩ ⟨1,1⟩ 5))) (.leaf ⟨10,67⟩ ⟨126,-12⟩ ⟨0,0⟩ 3))
private theorem c_22 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-15,87⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-3,9⟩ ⟨204,56⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨1,9⟩ ⟨204,56⟩ ⟨1,1⟩ 5) (.leaf ⟨1,3⟩ ⟨194,72⟩ ⟨1,1⟩ 3))) (.leaf ⟨-3,34⟩ ⟨64,4⟩ ⟨0,0⟩ 3))
private theorem c_23 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree false (442368) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨200,64⟩ ⟨1,1⟩ 4) (.leaf ⟨3,8⟩ ⟨136,-40⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,8⟩ ⟨128,0⟩ ⟨1,0⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨-7,62⟩ ⟨128,6⟩ ⟨0,0⟩ 4) (.leaf ⟨-7,51⟩ ⟨116,14⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,-4⟩ ⟨1,0⟩ 3)))
private theorem c_25 : checkTwoVarTree false (442368) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (442368) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitX2 (.leaf ⟨3,36⟩ ⟨66,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨8,61⟩ ⟨134,0⟩ ⟨0,0⟩ 2))
private theorem c_28 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-983040) (-32768) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_14 t_29
private theorem c_30 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-983040) (-65536) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_14 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,48⟩ ⟨1,1⟩ 3)) (.leaf ⟨1,43⟩ ⟨86,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨202,64⟩ ⟨1,1⟩ 3)) (.leaf ⟨1,12⟩ ⟨146,-16⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,21⟩ ⟨46,-8⟩ ⟨0,0⟩ 5))
private theorem c_31 : checkTwoVarTree false (409600) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨194,64⟩ ⟨1,1⟩ 6) (.leaf ⟨1,2⟩ ⟨150,-42⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨1,2⟩ ⟨138,-52⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨1,0⟩ 4))) .skip)
private theorem c_32 : checkTwoVarTree false (442368) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.leaf ⟨1,12⟩ ⟨32,0⟩ ⟨0,0⟩ 6)
private theorem c_34 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-983040) (-98304) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-24⟩ ⟨1,0⟩ 4) (.leaf ⟨-16,67⟩ ⟨144,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨154,-18⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-14,65⟩ ⟨136,8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨148,-44⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,43⟩ ⟨112,-4⟩ ⟨0,0⟩ 5))
private theorem c_36 : checkTwoVarTree false (409600) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨152,-48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨7,42⟩ ⟨118,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨142,16⟩ ⟨1,0⟩ 3))) .skip)
private theorem c_37 : checkTwoVarTree false (442368) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.leaf ⟨3,43⟩ ⟨144,0⟩ ⟨0,0⟩ 4)
private theorem c_39 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-983040) (-32768) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_35 t_40
private theorem c_41 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-983040) (-65536) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitY2 t_30 t_41
private theorem c_42 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_30 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,77⟩ ⟨128,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨3,36⟩ ⟨68,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨88,-22⟩ ⟨-43,-154⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,78⟩ ⟨136,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,8⟩ ⟨184,48⟩ ⟨1,1⟩ 5)) (.leaf ⟨80,-16⟩ ⟨-26,-155⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,68⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_43 : checkTwoVarTree false (475136) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,67⟩ ⟨132,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨-6,65⟩ ⟨136,14⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_44 : checkTwoVarTree false (507904) (933888) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨3,62⟩ ⟨142,16⟩ ⟨0,0⟩ 2) (.leaf ⟨9,48⟩ ⟨136,0⟩ ⟨0,0⟩ 2))
private theorem c_46 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-983040) (-98304) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,63⟩ ⟨112,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,7⟩ ⟨186,64⟩ ⟨1,1⟩ 4)) (.leaf ⟨5,22⟩ ⟨160,-18⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-2,5⟩ ⟨214,68⟩ ⟨1,1⟩ 5) (.leaf ⟨-8,65⟩ ⟨132,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,8⟩ ⟨128,-4⟩ ⟨1,0⟩ 4)))
private theorem c_48 : checkTwoVarTree false (475136) (925696) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨1,57⟩ ⟨128,-12⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨1,42⟩ ⟨104,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨170,0⟩ ⟨1,0⟩ 3)))
private theorem c_49 : checkTwoVarTree false (475136) (942080) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (475136) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,57⟩ ⟨128,-12⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨7,20⟩ ⟨164,-40⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨142,-8⟩ ⟨1,0⟩ 3))) .skip)
private theorem c_51 : checkTwoVarTree false (507904) (933888) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.leaf ⟨4,13⟩ ⟨42,-4⟩ ⟨0,0⟩ 5)
private theorem c_53 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-983040) (-32768) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_47 t_54
private theorem c_55 : checkTwoVarTree false (491520) (933888) (32768) (16384) (-983040) (-65536) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree false (491520) (966656) (32768) (16384) (-983040) (-65536) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_42 t_57
private theorem c_58 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-983040) (-65536) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_42 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-983040) (-65536) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) t_60 = true := combine_splitY2 (by decide) c_58 c_59

def s2_tree_109 : TwoVarTree := t_60
theorem s2_cert_109 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) s2_tree_109 = true := c_60

end DualSmale
