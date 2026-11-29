import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 3) (.leafQ3 4)))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-983040) (-98304) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (589824) (688128) (65536) (32768) (-1015808) (-114688) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (557056) (753664) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-4⟩ 5)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨102,0⟩ 4))))))
private theorem c_3 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1032192) (-114688) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.splitX3 .skip (.leaf ⟨132,-6⟩ ⟨17,-109⟩ ⟨0,0⟩ 6)) (.splitY2 (.leafQ3 5) (.leaf ⟨53,126⟩ ⟨144,-28⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨48,-4⟩ ⟨9,-36⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitX3 .skip (.leaf ⟨132,-10⟩ ⟨19,-109⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨37,131⟩ ⟨128,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨39,110⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_4 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-999424) (-114688) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-1015808) (-114688) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-1015808) (-114688) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree false (589824) (688128) (65536) (32768) (-1015808) (-81920) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree false (557056) (753664) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨64,-28⟩ 6) (.splitY2 .skip (.leaf ⟨19,125⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨19,126⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3)))))))
private theorem c_10 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1032192) (-81920) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨112,28⟩ ⟨47,-72⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,8⟩ ⟨20,-51⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitX3 .skip (.leaf ⟨60,127⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨128,16⟩ ⟨36,-103⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨56,-4⟩ ⟨6,-51⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨54,121⟩ ⟨128,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨17,110⟩ ⟨128,8⟩ ⟨0,0⟩ 3))))
private theorem c_11 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-999424) (-81920) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-1015808) (-81920) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-1015808) (-81920) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨17,-45⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨15,-36⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨14,-1⟩ ⟨3,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨43,73⟩ ⟨64,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨68,-10⟩ ⟨10,-57⟩ ⟨0,0⟩ 4) (.leaf ⟨41,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_16 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-98304) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-983040) (-98304) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 6))) (.splitX3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leafQ3 6))))
private theorem c_18 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-1015808) (-114688) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leafQ3 4)))
private theorem c_19 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1032192) (-122880) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨100,-4⟩ 7)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,16⟩ 7))))
private theorem c_20 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1032192) (-106496) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1032192) (-114688) (16384) (16384) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leafQ3 4) (.splitY2 (.leaf ⟨16,139⟩ ⟨128,24⟩ ⟨0,0⟩ 3) (.leaf ⟨128,6⟩ ⟨53,-123⟩ ⟨0,0⟩ 3))) (.leaf ⟨36,2⟩ ⟨19,-40⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨112,16⟩ ⟨68,-123⟩ ⟨0,0⟩ 4) (.leaf ⟨96,0⟩ ⟨60,-137⟩ ⟨0,0⟩ 2)))
private theorem c_22 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-999424) (-114688) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,23⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨27,64⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨23,66⟩ ⟨132,24⟩ ⟨0,0⟩ 3) .skip))
private theorem c_24 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-1015808) (-114688) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_18 t_25
private theorem c_26 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-114688) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 7)) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 4))))) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 7) (.leaf ⟨144,24⟩ ⟨73,-118⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨144,0⟩ ⟨47,-103⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-2⟩ ⟨0,1⟩ ⟨104,28⟩ 5)) (.leaf ⟨29,59⟩ ⟨64,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_27 : checkTwoVarTree false (688128) (688128) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leaf ⟨13,28⟩ ⟨48,6⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitX2 (.leaf ⟨130,2⟩ ⟨61,-113⟩ ⟨0,0⟩ 3) (.leaf ⟨43,91⟩ ⟨128,14⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨60,-113⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree false (753664) (688128) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-1015808) (-81920) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,12⟩ 8))) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,14⟩ 5) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,18⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,16⟩ 5))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨102,10⟩ 4) (.leaf ⟨53,60⟩ ⟨128,-28⟩ ⟨0,0⟩ 4))))
private theorem c_30 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1032192) (-90112) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,20⟩ 5) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,20⟩ 6)))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨102,8⟩ 6) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,8⟩ 5))))
private theorem c_31 : checkTwoVarTree false (688128) (737280) (32768) (16384) (-1032192) (-73728) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,8⟩ 5)) (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨7,43⟩ ⟨64,20⟩ ⟨0,0⟩ 4) (.leaf ⟨28,61⟩ ⟨114,-10⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree false (688128) (770048) (32768) (16384) (-1032192) (-73728) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1032192) (-73728) (16384) (8192) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_30 t_33
private theorem c_34 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1032192) (-81920) (16384) (16384) t_34 = true := combine_splitY3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨17,134⟩ ⟨128,26⟩ ⟨0,0⟩ 3) (.leaf ⟨128,20⟩ ⟨69,-122⟩ ⟨0,0⟩ 3)) (.leaf ⟨52,2⟩ ⟨31,-60⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨112,2⟩ ⟨46,-139⟩ ⟨0,0⟩ 4) (.leaf ⟨96,12⟩ ⟨84,-137⟩ ⟨0,0⟩ 2)))
private theorem c_35 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-999424) (-81920) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨37,92⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨18,65⟩ ⟨128,30⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨80,-8⟩ ⟨62,-149⟩ ⟨0,0⟩ 3) .skip))
private theorem c_37 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-1015808) (-81920) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_29 t_38
private theorem c_39 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-81920) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := .splitY3 t_26 t_39
private theorem c_40 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_26 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨79,134⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨75,117⟩ ⟨128,-14⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨128,4⟩ ⟨79,-111⟩ ⟨0,0⟩ 4) (.leaf ⟨112,8⟩ ⟨84,-129⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 6) (.leaf ⟨48,8⟩ ⟨36,-61⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨55,-116⟩ ⟨0,0⟩ 2)))
private theorem c_41 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-950272) (-98304) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-983040) (-98304) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_17 t_42
private theorem c_43 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-983040) (-98304) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_17 c_42
private def t_44 : TwoVarTree := .splitY2 t_0 t_43
private theorem c_44 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-98304) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_0 c_43
private def t_45 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_45 : checkTwoVarTree false (589824) (589824) (65536) (65536) (-983040) (-32768) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.splitY2 .skip (.leafQ3 8))) (.splitY2 (.splitX2 .skip (.leaf ⟨69,134⟩ ⟨128,12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨71,122⟩ ⟨112,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨63,107⟩ ⟨128,4⟩ ⟨0,0⟩ 2))))))
private theorem c_46 : checkTwoVarTree false (720896) (589824) (65536) (65536) (-1015808) (-49152) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨128,16⟩ ⟨85,-108⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨112,0⟩ ⟨66,-107⟩ ⟨0,0⟩ 3))))) (.splitY2 (.leaf ⟨128,0⟩ ⟨43,-66⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨50,125⟩ ⟨112,14⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-8⟩ ⟨60,-107⟩ ⟨0,0⟩ 2))))))
private theorem c_47 : checkTwoVarTree false (720896) (589824) (65536) (65536) (-1015808) (-16384) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree false (720896) (589824) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_49 : checkTwoVarTree false (720896) (589824) (65536) (65536) (-950272) (-32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (720896) (589824) (65536) (65536) (-983040) (-32768) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_45 t_50
private theorem c_51 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-983040) (-32768) (65536) (32768) t_51 = true := combine_splitX2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree false (589824) (688128) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨61,89⟩ ⟨180,-28⟩ ⟨0,1⟩ 3)))))))
private theorem c_53 : checkTwoVarTree false (557056) (753664) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 3)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,31⟩ ⟨32,0⟩ ⟨0,0⟩ 4)))))) (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨69,92⟩ ⟨164,-4⟩ ⟨0,1⟩ 3)) (.leaf ⟨5,72⟩ ⟨64,12⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨17,-104⟩ ⟨0,0⟩ 7) (.leaf ⟨28,127⟩ ⟨128,-8⟩ ⟨0,0⟩ 6)) (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_54 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨8,105⟩ ⟨128,20⟩ ⟨0,0⟩ 4) (.leaf ⟨112,10⟩ ⟨47,-141⟩ ⟨0,0⟩ 4)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨33,64⟩ ⟨196,24⟩ ⟨0,1⟩ 7)))))) (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨18,69⟩ ⟨64,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨144,28⟩ ⟨63,-124⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨17,-104⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_55 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (622592) (753664) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_53 t_56
private theorem c_57 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY2 t_52 t_57
private theorem c_58 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨104,4⟩ ⟨31,-73⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨122,-20⟩ ⟨21,-115⟩ ⟨0,0⟩ 3) (.leaf ⟨50,111⟩ ⟨144,-10⟩ ⟨0,0⟩ 3)))))
private theorem c_59 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-32768) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-983040) (-32768) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,16⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨96,14⟩ 6))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,15⟩ ⟨16,4⟩ ⟨0,0⟩ 4)))))) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨140,-2⟩ ⟨47,-103⟩ ⟨0,0⟩ 6)) (.splitX2 .skip (.leaf ⟨136,-4⟩ ⟨45,-103⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨104,22⟩ ⟨41,-69⟩ ⟨0,0⟩ 3) (.leaf ⟨11,73⟩ ⟨64,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨27,-59⟩ ⟨0,0⟩ 4))))
private theorem c_61 : checkTwoVarTree false (688128) (688128) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.leafQ3 4) (.leaf ⟨29,42⟩ ⟨64,-8⟩ ⟨0,0⟩ 7)) (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨60,-113⟩ ⟨0,0⟩ 5)) (.leaf ⟨52,85⟩ ⟨128,-4⟩ ⟨0,0⟩ 8))) (.splitX2 (.leaf ⟨118,-8⟩ ⟨50,-113⟩ ⟨0,0⟩ 3) (.leaf ⟨48,-2⟩ ⟨35,-55⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 6) (.leaf ⟨96,4⟩ ⟨89,-126⟩ ⟨0,0⟩ 4)))
private theorem c_62 : checkTwoVarTree false (753664) (688128) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-1015808) (-49152) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,13⟩ ⟨14,4⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨37,102⟩ ⟨128,10⟩ ⟨0,0⟩ 3)))))) (.splitY2 (.splitX2 .skip (.leaf ⟨36,67⟩ ⟨64,-6⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨144,10⟩ ⟨46,-105⟩ ⟨0,0⟩ 3) (.leaf ⟨40,133⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,59⟩ ⟨64,10⟩ ⟨0,0⟩ 4))))
private theorem c_64 : checkTwoVarTree false (688128) (688128) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨124,4⟩ ⟨61,-113⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨60,-113⟩ ⟨0,0⟩ 5) (.leaf ⟨112,-2⟩ ⟨65,-113⟩ ⟨0,0⟩ 2))) (.leaf ⟨32,0⟩ ⟨17,-27⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨59,-114⟩ ⟨0,0⟩ 3) (.leaf ⟨41,83⟩ ⟨128,4⟩ ⟨0,0⟩ 5)) (.leaf ⟨42,81⟩ ⟨152,12⟩ ⟨0,0⟩ 4)))
private theorem c_65 : checkTwoVarTree false (753664) (688128) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-1015808) (-16384) (32768) (16384) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY3 t_63 t_66
private theorem c_67 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 5))
private theorem c_68 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-950272) (-32768) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-983040) (-32768) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨20,127⟩ ⟨128,26⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨4,127⟩ ⟨128,48⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 3))) (.leaf ⟨56,99⟩ ⟨128,-20⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 3)) (.leaf ⟨39,99⟩ ⟨128,4⟩ ⟨0,0⟩ 3))))
private theorem c_70 : checkTwoVarTree false (671744) (737280) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 6) (.leaf ⟨112,8⟩ ⟨72,-135⟩ ⟨0,0⟩ 2)))
private theorem c_71 : checkTwoVarTree false (704512) (729088) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨100,18⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨100,-10⟩ 5)) (.leaf ⟨4,47⟩ ⟨64,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-16⟩ ⟨37,-136⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨56,-1⟩ ⟨28,-74⟩ ⟨0,0⟩ 3) (.leaf ⟨20,77⟩ ⟨124,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,8⟩ ⟨45,-60⟩ ⟨0,0⟩ 2)))
private theorem c_72 : checkTwoVarTree false (704512) (745472) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (704512) (737280) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree false (688128) (737280) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 3)
private theorem c_75 : checkTwoVarTree false (688128) (737280) (32768) (16384) (-950272) (-32768) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (688128) (737280) (32768) (16384) (-983040) (-32768) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨57,83⟩ ⟨128,-16⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨64,0⟩ ⟨17,-62⟩ ⟨0,0⟩ 3) (.leaf ⟨48,-2⟩ ⟨23,-61⟩ ⟨0,0⟩ 4))) (.leaf ⟨112,-4⟩ ⟨36,-139⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 7) (.leaf ⟨112,24⟩ ⟨79,-138⟩ ⟨0,0⟩ 4)) (.leaf ⟨112,12⟩ ⟨64,-139⟩ ⟨0,0⟩ 2)))
private theorem c_77 : checkTwoVarTree false (671744) (761856) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨56,6⟩ ⟨31,-70⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-4⟩ ⟨40,-139⟩ ⟨0,0⟩ 3)) (.leaf ⟨29,80⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨32,85⟩ ⟨128,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨96,8⟩ ⟨61,-139⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,14⟩ ⟨69,-139⟩ ⟨0,0⟩ 2)))
private theorem c_78 : checkTwoVarTree false (671744) (778240) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (671744) (770048) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨46,85⟩ ⟨152,-12⟩ ⟨0,0⟩ 6) (.leaf ⟨48,-6⟩ ⟨25,-76⟩ ⟨0,0⟩ 7)) (.leaf ⟨96,16⟩ ⟨90,-151⟩ ⟨0,0⟩ 4))
private theorem c_80 : checkTwoVarTree false (704512) (770048) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (688128) (770048) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.leaf ⟨31,68⟩ ⟨128,-2⟩ ⟨0,0⟩ 4)
private theorem c_82 : checkTwoVarTree false (688128) (770048) (32768) (16384) (-950272) (-32768) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (688128) (770048) (32768) (16384) (-983040) (-32768) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_76 t_83
private theorem c_84 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-983040) (-32768) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨39,74⟩ ⟨128,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨31,64⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,12⟩ ⟨95,-143⟩ ⟨0,0⟩ 3)) (.leaf ⟨29,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨25,62⟩ ⟨144,14⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨15,24⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_85 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-983040) (-32768) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-983040) (-32768) (65536) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_69 t_86
private theorem c_87 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-983040) (-32768) (65536) (32768) t_87 = true := combine_splitY2 (by decide) c_69 c_86
private def t_88 : TwoVarTree := .splitX2 t_60 t_87
private theorem c_88 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-983040) (-32768) (65536) (32768) t_88 = true := combine_splitX2 (by decide) c_60 c_87
private def t_89 : TwoVarTree := .splitY2 t_51 t_88
private theorem c_89 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-32768) (65536) (32768) t_89 = true := combine_splitY2 (by decide) c_51 c_88
private def t_90 : TwoVarTree := .splitY3 t_44 t_89
private theorem c_90 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-65536) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_44 c_89
private def t_91 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_91 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-65536) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-65536) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leafQ3 6) (.leafQ3 5)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨128,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_93 : checkTwoVarTree false (851968) (557056) (65536) (32768) (-983040) (-98304) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leafQ3 4) (.leafQ3 5)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leaf ⟨78,8⟩ ⟨55,-47⟩ ⟨0,0⟩ 4) (.leaf ⟨67,97⟩ ⟨128,12⟩ ⟨0,0⟩ 4)))) (.leaf ⟨90,91⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_94 : checkTwoVarTree false (819200) (557056) (32768) (32768) (-983040) (-32768) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.leaf ⟨32,0⟩ ⟨24,-21⟩ ⟨0,0⟩ 2) (.leaf ⟨96,0⟩ ⟨123,-118⟩ ⟨0,0⟩ 5))
private theorem c_95 : checkTwoVarTree false (884736) (557056) (32768) (32768) (-983040) (-32768) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (851968) (557056) (65536) (32768) (-983040) (-32768) (65536) (32768) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY3 t_93 t_96
private theorem c_97 : checkTwoVarTree false (851968) (557056) (65536) (32768) (-983040) (-65536) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨56,1⟩ ⟨46,-50⟩ ⟨0,0⟩ 4))) (.leaf ⟨5,5⟩ ⟨8,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,14⟩ ⟨95,-101⟩ ⟨0,0⟩ 6) (.leaf ⟨51,71⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨81,82⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_98 : checkTwoVarTree false (819200) (606208) (32768) (16384) (-983040) (-65536) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨78,-101⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨79,-101⟩ ⟨0,0⟩ 5)) (.leaf ⟨49,60⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨112,0⟩ ⟨89,-119⟩ ⟨0,0⟩ 4) (.leaf ⟨6,7⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨50,61⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_99 : checkTwoVarTree false (819200) (638976) (32768) (16384) (-983040) (-65536) (65536) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree false (819200) (622592) (32768) (32768) (-983040) (-65536) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.leaf ⟨37,48⟩ ⟨120,24⟩ ⟨0,0⟩ 6) .skip)
private theorem c_101 : checkTwoVarTree false (884736) (622592) (32768) (32768) (-983040) (-65536) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (851968) (622592) (65536) (32768) (-983040) (-65536) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_97 t_102
private theorem c_103 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-983040) (-65536) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_104 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-851968) (-65536) (65536) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-917504) (-65536) (131072) (65536) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree false (983040) (589824) (65536) (65536) (-917504) (-65536) (131072) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-917504) (-65536) (131072) (65536) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨61,75⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨56,61⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨29,60⟩ ⟨112,10⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨34,37⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨23,38⟩ ⟨84,6⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨4,5⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨31,66⟩ ⟨152,22⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨21,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_108 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-983040) (-65536) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_109 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-851968) (-65536) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-917504) (-65536) (131072) (65536) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree false (851968) (753664) (65536) (32768) (-917504) (-65536) (131072) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-917504) (-65536) (131072) (65536) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .skip
private theorem c_113 : checkTwoVarTree false (983040) (720896) (65536) (65536) (-917504) (-65536) (131072) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-917504) (-65536) (131072) (65536) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY2 t_107 t_114
private theorem c_115 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-917504) (-65536) (131072) (65536) t_115 = true := combine_splitY2 (by decide) c_107 c_114
private def t_116 : TwoVarTree := .splitX2 t_92 t_115
private theorem c_116 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-917504) (-65536) (131072) (65536) t_116 = true := combine_splitX2 (by decide) c_92 c_115

def s2_tree_113 : TwoVarTree := t_116
theorem s2_cert_113 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-917504) (-65536) (131072) (65536) s2_tree_113 = true := c_116

end DualSmale
