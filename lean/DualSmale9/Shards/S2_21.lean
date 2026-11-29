import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨160,-14⟩ ⟨-1,0⟩ ⟨0,0⟩ 5)
private theorem c_0 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-884736) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨68,-4⟩ ⟨0,0⟩ ⟨-3,80⟩ 3) (.leaf ⟨122,-2⟩ ⟨0,0⟩ ⟨-5,119⟩ 2)) (.splitX2 (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨-7,64⟩ 6) (.leaf ⟨5,-130⟩ ⟨0,0⟩ ⟨128,20⟩ 6))) (.splitY3 (.leaf ⟨106,-4⟩ ⟨0,0⟩ ⟨5,128⟩ 4) (.leaf ⟨66,0⟩ ⟨0,0⟩ ⟨1,68⟩ 3)))
private theorem c_1 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (360448) (-901120) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,-118⟩ ⟨0,0⟩ ⟨128,20⟩ 3) (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨-3,121⟩ 2)) (.splitY3 (.leaf ⟨-5,-68⟩ ⟨0,0⟩ ⟨80,-4⟩ 4) (.leaf ⟨3,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_2 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (360448) (-901120) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (360448) (-901120) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨100,34⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨98,-28⟩ ⟨-1,-1⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-22⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨-5,114⟩ 4) (.splitY3 (.leaf ⟨116,-6⟩ ⟨0,0⟩ ⟨3,130⟩ 3) (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨1,114⟩ 2))))
private theorem c_4 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (360448) (-901120) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,44⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨102,36⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨-6,115⟩ 5) (.splitY3 (.leaf ⟨30,-1⟩ ⟨0,0⟩ ⟨0,32⟩ 3) (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨1,115⟩ 2))))
private theorem c_5 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (360448) (-901120) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (360448) (-901120) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,-67⟩ ⟨0,0⟩ ⟨64,2⟩ 3) (.leaf ⟨-4,-79⟩ ⟨0,0⟩ ⟨64,0⟩ 2)) (.splitY3 (.leaf ⟨60,-2⟩ ⟨0,0⟩ ⟨1,64⟩ 3) (.leaf ⟨3,-140⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_7 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (360448) (-901120) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (360448) (-901120) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (360448) (-901120) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_10 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (360448) (-868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (360448) (-884736) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_0 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (327680) (-884736) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,55⟩ 4)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_13 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (327680) (-884736) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (327680) (-884736) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_15 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (327680) (-819200) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (327680) (-851968) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_17 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (294912) (-884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_18 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (360448) (-884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨-6,115⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 2) (.splitY3 (.leaf ⟨-3,-31⟩ ⟨0,0⟩ ⟨32,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-8⟩ ⟨-1,-1⟩ 2)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitY3 (.splitX3 (.leaf ⟨70,-2⟩ ⟨0,0⟩ ⟨-3,58⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,109⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (360448) (-884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (360448) (-884736) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (327680) (-884736) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_22 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (327680) (-819200) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (327680) (-851968) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨-3,58⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,109⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨106,24⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,55⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_24 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (327680) (-884736) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_25 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (327680) (-819200) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (327680) (-851968) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (327680) (-851968) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨9,-141⟩ ⟨0,0⟩ ⟨112,20⟩ 5) (.splitY3 (.leaf ⟨132,-4⟩ ⟨0,0⟩ ⟨1,128⟩ 3) (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨2,117⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_28 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (327680) (-851968) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (327680) (-851968) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,24⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨112,40⟩ ⟨0,0⟩ 8)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_30 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (327680) (-851968) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_31 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (327680) (-851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (327680) (-851968) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨104,-4⟩ ⟨0,0⟩ ⟨-4,77⟩ 4) (.splitY3 (.leaf ⟨-1,-72⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨1,77⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,51⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_33 : checkTwoVarTree false (-950272) (212992) (32768) (16384) (327680) (-851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_34 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (294912) (-884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨-4,77⟩ 3) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨0,111⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨-4,77⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨106,-12⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_35 : checkTwoVarTree false (-966656) (245760) (16384) (16384) (360448) (-884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨-4,77⟩ 3) (.splitY3 (.leaf ⟨130,0⟩ ⟨0,0⟩ ⟨0,111⟩ 3) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨1,78⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,51⟩ 3))
private theorem c_36 : checkTwoVarTree false (-933888) (245760) (16384) (16384) (360448) (-884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (360448) (-884736) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_34 t_37
private theorem c_38 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (327680) (-884736) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_39 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (327680) (-819200) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (327680) (-851968) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_33 t_40
private theorem c_41 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (327680) (-851968) (65536) (65536) t_41 = true := combine_splitY2 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .splitX2 t_32 t_41
private theorem c_42 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (327680) (-851968) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_32 c_41
private def t_43 : TwoVarTree := .splitY2 t_29 t_42
private theorem c_43 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (327680) (-851968) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_29 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨41,1⟩ ⟨0,0⟩ ⟨-2,28⟩ 4) .skip) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_44 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (327680) (-851968) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (327680) (-851968) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_16 t_45
private theorem c_46 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (327680) (-851968) (65536) (65536) t_46 = true := combine_splitY2 (by decide) c_16 c_45

def s2_tree_21 : TwoVarTree := t_46
theorem s2_cert_21 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (327680) (-851968) (65536) (65536) s2_tree_21 = true := c_46

end DualSmale
