import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_0 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-4,0⟩ ⟨106,-26⟩ ⟨1,11⟩ 2) (.leaf ⟨-2,-1⟩ ⟨76,0⟩ ⟨0,7⟩ 2)) (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨61,-2⟩ ⟨0,0⟩ 3) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (868352) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨0,0⟩ ⟨16,0⟩ 3) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨128,-12⟩ 4))) (.splitY3 (.leaf ⟨0,47⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨-2,31⟩ ⟨1,-1⟩ ⟨152,-8⟩ 5))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨33,89⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨-1,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (294912) (901120) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,44⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨118,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨140,2⟩ 5)) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨154,-16⟩ 5))) (.splitY3 (.leaf ⟨1,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-3,83⟩ ⟨0,0⟩ ⟨148,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (294912) (901120) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (294912) (901120) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨33,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 .skip (.leaf ⟨33,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨138,-16⟩ 3)) (.splitY3 (.leaf ⟨-1,10⟩ ⟨0,0⟩ ⟨17,1⟩ 3) (.leaf ⟨-1,32⟩ ⟨0,0⟩ ⟨64,0⟩ 3))))
private theorem c_5 : checkTwoVarTree true (-1015808) (344064) (32768) (16384) (294912) (901120) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,6⟩ ⟨1,-2⟩ ⟨168,-16⟩ 4))) (.splitY3 (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,10⟩ ⟨1,-2⟩ ⟨152,-24⟩ 3))) .skip))
private theorem c_6 : checkTwoVarTree true (-1015808) (376832) (32768) (16384) (294912) (901120) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (294912) (901120) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨35,89⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leaf ⟨22,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,-79⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨136,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨122,4⟩ 6)) (.leaf ⟨22,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.leaf ⟨1,63⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,65⟩ ⟨0,0⟩ ⟨134,-2⟩ 4)))
private theorem c_8 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (294912) (901120) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (294912) (901120) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (901120) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY3 t_1 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (884736) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,-64⟩ 3)) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨56,6⟩ ⟨0,0⟩ ⟨3,-72⟩ 2) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨-3,-146⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 3)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 6)))
private theorem c_12 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (360448) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨-2,-1⟩ ⟨70,-6⟩ ⟨0,7⟩ 4) (.leaf ⟨-6,77⟩ ⟨0,0⟩ ⟨126,8⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 3))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨-2,-1⟩ ⟨78,-16⟩ ⟨-1,7⟩ 4) (.leaf ⟨46,0⟩ ⟨0,0⟩ ⟨-2,-79⟩ 3))) (.leaf ⟨4,91⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) .skip)))
private theorem c_13 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (360448) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3) (.splitY3 (.leaf ⟨5,44⟩ ⟨0,0⟩ ⟨66,-2⟩ 3) (.leaf ⟨4,69⟩ ⟨0,0⟩ ⟨118,-4⟩ 4)))
private theorem c_14 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (360448) (868352) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (360448) (868352) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (868352) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-9,47⟩ ⟨0,0⟩ ⟨82,16⟩ 4) (.leaf ⟨-8,65⟩ ⟨0,0⟩ ⟨130,8⟩ 5)) (.splitY3 (.leaf ⟨0,31⟩ ⟨0,0⟩ ⟨56,0⟩ 5) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,8⟩ 4) (.leaf ⟨-1,32⟩ ⟨0,0⟩ ⟨64,0⟩ 4))))
private theorem c_17 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (360448) (901120) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,74⟩ ⟨0,0⟩ ⟨126,-2⟩ 4) (.splitY2 (.leaf ⟨4,63⟩ ⟨0,0⟩ ⟨124,-10⟩ 5) (.leaf ⟨-8,65⟩ ⟨0,0⟩ ⟨132,6⟩ 4))) (.splitY3 (.leaf ⟨1,78⟩ ⟨0,0⟩ ⟨136,-6⟩ 4) (.splitY2 (.leaf ⟨-1,64⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨-1,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (360448) (901120) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (360448) (901120) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-7,64⟩ ⟨0,0⟩ ⟨128,16⟩ 4) (.leaf ⟨2,7⟩ ⟨1,-1⟩ ⟨160,-50⟩ 5)) (.splitY3 (.leaf ⟨-1,63⟩ ⟨0,0⟩ ⟨128,-6⟩ 6) (.leaf ⟨-2,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (360448) (901120) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨122,-14⟩ 4) (.leaf ⟨3,8⟩ ⟨1,0⟩ ⟨166,-18⟩ 4)) (.splitY3 (.leaf ⟨1,64⟩ ⟨0,0⟩ ⟨128,-10⟩ 7) (.splitY2 (.leaf ⟨-1,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,7⟩ ⟨1,0⟩ ⟨174,20⟩ 3))))
private theorem c_21 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (360448) (901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (360448) (901120) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (901120) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_16 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (884736) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitX3 t_11 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (327680) (884736) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_11 c_24
private def t_26 : TwoVarTree := .splitY3 t_0 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (327680) (851968) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_0 c_25
private def t_27 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 4))))))
private theorem c_27 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (327680) (819200) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 3)) (.splitX3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3))))
private theorem c_28 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (294912) (868352) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨36,87⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨130,0⟩ 5) (.leaf ⟨25,58⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨158,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨150,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨150,16⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨198,4⟩ 3)))))
private theorem c_29 : checkTwoVarTree true (-884736) (294912) (32768) (32768) (278528) (901120) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨1,95⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leaf ⟨1,80⟩ ⟨0,0⟩ ⟨140,-4⟩ 4))
private theorem c_30 : checkTwoVarTree true (-884736) (294912) (32768) (32768) (311296) (901120) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-884736) (294912) (32768) (32768) (294912) (901120) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (-819200) (294912) (32768) (32768) (294912) (901120) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (294912) (901120) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨9,22⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,-81⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-11,-128⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨144,26⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨146,8⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨174,22⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨146,30⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (278528) (901120) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨2,81⟩ ⟨0,0⟩ ⟨140,-2⟩ 3) (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨170,18⟩ 4))
private theorem c_35 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (311296) (901120) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (294912) (901120) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨192,14⟩ 4) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨202,34⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨210,22⟩ 3)) .skip)) .skip) (.splitY3 (.leaf ⟨8,89⟩ ⟨0,0⟩ ⟨152,-10⟩ 3) .skip))
private theorem c_37 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (294912) (901120) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (294912) (901120) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (294912) (901120) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitY3 t_28 t_39
private theorem c_40 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (294912) (884736) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_28 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-64⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 3) (.splitY3 (.leaf ⟨2,23⟩ ⟨0,0⟩ ⟨34,0⟩ 3) (.leaf ⟨5,77⟩ ⟨0,0⟩ ⟨130,-6⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 3) (.splitY3 (.leaf ⟨8,79⟩ ⟨0,0⟩ ⟨116,0⟩ 3) .skip))))
private theorem c_41 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (360448) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,78⟩ ⟨0,0⟩ ⟨130,-8⟩ 4) (.splitY2 (.leaf ⟨-2,55⟩ ⟨0,0⟩ ⟨102,-4⟩ 4) (.leaf ⟨-9,32⟩ ⟨0,0⟩ ⟨64,12⟩ 4))) (.splitY3 (.leaf ⟨1,31⟩ ⟨0,0⟩ ⟨54,-2⟩ 5) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6)))) .skip)
private theorem c_42 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (360448) (901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-9,63⟩ ⟨0,0⟩ ⟨122,14⟩ 5) (.leaf ⟨-10,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨2,63⟩ ⟨0,0⟩ ⟨124,-2⟩ 5) (.leaf ⟨1,32⟩ ⟨0,0⟩ ⟨64,-8⟩ 4)) (.splitY2 (.leaf ⟨0,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,7⟩ ⟨1,0⟩ ⟨188,46⟩ 3)))) .skip)
private theorem c_43 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (360448) (901120) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (360448) (901120) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (360448) (884736) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX3 t_40 t_45
private theorem c_46 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (327680) (884736) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitY3 t_27 t_46
private theorem c_47 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (327680) (851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_27 c_46
private def t_48 : TwoVarTree := .splitX2 t_26 t_47
private theorem c_48 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (327680) (851968) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_26 c_47
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨112,2⟩ ⟨0,0⟩ ⟨3,-132⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-64⟩ 3)))))
private theorem c_49 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (327680) (819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨55,0⟩ ⟨0,0⟩ ⟨2,-72⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 2)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-3,15⟩ 3) (.splitX3 (.leaf ⟨0,-1⟩ ⟨63,3⟩ ⟨0,0⟩ 4) (.leaf ⟨5,45⟩ ⟨0,0⟩ ⟨64,0⟩ 5)))))))
private theorem c_50 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (327680) (819200) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (327680) (819200) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_52 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (819200) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨-5,56⟩ ⟨0,0⟩ ⟨64,10⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 3)))))
private theorem c_53 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (819200) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (327680) (819200) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (327680) (819200) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨-8,0⟩ ⟨152,0⟩ ⟨-4,15⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,-21⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-128⟩ 3)))
private theorem c_56 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (294912) (868352) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (294912) (901120) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨23,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨-2,5⟩ ⟨1,0⟩ ⟨140,48⟩ 3)) (.leaf ⟨-2,9⟩ ⟨1,-3⟩ ⟨182,8⟩ 6)))
private theorem c_58 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (278528) (901120) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,16⟩ ⟨0,0⟩ ⟨31,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨70,6⟩ 5)) (.leaf ⟨-1,66⟩ ⟨0,0⟩ ⟨128,0⟩ 3))
private theorem c_59 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (311296) (901120) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (294912) (901120) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (294912) (901120) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (294912) (884736) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (294912) (884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,-21⟩ 5)) (.leaf ⟨3,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,-21⟩ 5) (.leaf ⟨3,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_64 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (294912) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-3,-74⟩ 4) (.leaf ⟨-1,8⟩ ⟨1,-1⟩ ⟨164,16⟩ 4)))
private theorem c_65 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (294912) (901120) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (294912) (884736) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (294912) (884736) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .splitY2 t_62 t_67
private theorem c_68 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (294912) (884736) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 5) (.splitY3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨13,-162⟩ 3) (.leaf ⟨2,63⟩ ⟨0,0⟩ ⟨124,-6⟩ 4)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨-7,62⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-4,32⟩ ⟨0,0⟩ ⟨70,9⟩ 4)) (.splitY3 (.leaf ⟨2,31⟩ ⟨0,0⟩ ⟨60,-2⟩ 4) (.leaf ⟨1,32⟩ ⟨0,0⟩ ⟨72,-6⟩ 5)))))
private theorem c_69 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (360448) (868352) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨118,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨130,6⟩ 4)) (.splitY3 (.leaf ⟨0,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨166,34⟩ 4)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨3,10⟩ ⟨1,-1⟩ ⟨190,-58⟩ 4) (.leafQ3 7)) (.splitY3 (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨160,8⟩ 6) (.leafQ3 6)))))
private theorem c_70 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (360448) (901120) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (360448) (884736) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX3 t_68 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (327680) (884736) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,-128⟩ 3)) (.splitX3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 3)))
private theorem c_73 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (294912) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨25,58⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX3 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨24,0⟩ ⟨0,0⟩ ⟨-3,-44⟩ 4))) (.splitX2 (.leafQ3 5) (.leafQ3 6)))) (.leaf ⟨5,95⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_74 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (294912) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,-128⟩ 4)) (.leaf ⟨7,95⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_75 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (294912) (868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (294912) (868352) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (868352) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨24,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨2,-7⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨2,-7⟩ ⟨128,0⟩ 3))) (.splitX2 (.leaf ⟨6,15⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.splitX3 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨1,-4⟩ ⟨142,26⟩ 5))))
private theorem c_78 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (278528) (892928) (16384) (8192) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨-2,3⟩ ⟨2,-3⟩ ⟨206,58⟩ 5)) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_79 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (278528) (909312) (16384) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (278528) (901120) (16384) (16384) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.leaf ⟨1,64⟩ ⟨0,0⟩ ⟨126,-4⟩ 3) (.leaf ⟨0,33⟩ ⟨0,0⟩ ⟨80,0⟩ 7))
private theorem c_81 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (311296) (901120) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (294912) (901120) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,-128⟩ 5) (.splitY2 (.leaf ⟨-5,23⟩ ⟨1,0⟩ ⟨186,42⟩ 3) (.splitX2 (.leaf ⟨0,3⟩ ⟨1,-3⟩ ⟨210,60⟩ 4) (.leafQ3 4)))) (.splitY3 (.leaf ⟨3,65⟩ ⟨0,0⟩ ⟨126,-10⟩ 4) (.leaf ⟨1,66⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_83 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (294912) (901120) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (294912) (901120) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨-5,15⟩ ⟨1,-1⟩ ⟨172,40⟩ 3)) (.leafQ3 5)) (.leafQ3 8)) (.splitY3 (.leaf ⟨1,49⟩ ⟨0,0⟩ ⟨112,-8⟩ 4) (.splitY2 (.leafQ3 5) (.leaf ⟨0,16⟩ ⟨0,-1⟩ ⟨120,-24⟩ 5))))
private theorem c_85 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (294912) (901120) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨-7,65⟩ ⟨0,0⟩ ⟨138,8⟩ 7)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨-5,18⟩ ⟨1,0⟩ ⟨154,38⟩ 3)) (.splitY3 (.leaf ⟨1,33⟩ ⟨0,0⟩ ⟨78,-2⟩ 4) (.splitY2 (.leaf ⟨1,24⟩ ⟨0,-1⟩ ⟨162,-26⟩ 5) (.leafQ3 4))))
private theorem c_86 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (294912) (901120) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (294912) (901120) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (901120) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitY3 t_77 t_88
private theorem c_89 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (884736) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_77 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨8,93⟩ ⟨0,0⟩ ⟨148,-14⟩ 3) (.leaf ⟨-7,79⟩ ⟨0,0⟩ ⟨148,16⟩ 3)) (.splitY3 (.leaf ⟨4,47⟩ ⟨0,0⟩ ⟨80,0⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨98,10⟩ 4)))
private theorem c_90 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (360448) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨10,93⟩ ⟨0,0⟩ ⟨144,-12⟩ 3) (.leaf ⟨-5,79⟩ ⟨0,0⟩ ⟨144,12⟩ 3)) (.splitY3 (.leaf ⟨9,79⟩ ⟨0,0⟩ ⟨132,-6⟩ 3) (.splitY2 (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨118,-10⟩ 4) (.leaf ⟨2,32⟩ ⟨0,0⟩ ⟨63,-8⟩ 4))))
private theorem c_91 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (360448) (868352) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (360448) (868352) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨3,-90⟩ 3) (.leaf ⟨-7,64⟩ ⟨0,0⟩ ⟨140,14⟩ 4)) (.splitY3 (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨122,-6⟩ 4) (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨142,-18⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨3,-88⟩ 3) (.leaf ⟨-3,32⟩ ⟨0,0⟩ ⟨70,6⟩ 5)) (.splitY3 (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨124,-4⟩ 4) (.leaf ⟨-12,65⟩ ⟨0,0⟩ ⟨146,16⟩ 7))))
private theorem c_93 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (360448) (868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (868352) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-9,65⟩ ⟨0,0⟩ ⟨142,10⟩ 5) (.splitY2 (.leaf ⟨7,30⟩ ⟨0,-1⟩ ⟨142,-56⟩ 7) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨154,26⟩ 6) (.leaf ⟨0,1⟩ ⟨1,-3⟩ ⟨204,24⟩ 7)))) (.splitY3 (.leaf ⟨2,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨184,38⟩ 4)))
private theorem c_95 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (360448) (901120) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-7,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip))) (.splitY3 (.leaf ⟨3,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip))
private theorem c_96 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (360448) (901120) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (360448) (901120) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,4⟩ ⟨0,-1⟩ ⟨96,-84⟩ 5) (.splitY2 (.leafQ3 5) (.leafQ3 4))) (.splitY3 (.leaf ⟨1,8⟩ ⟨1,0⟩ ⟨160,24⟩ 4) (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨184,54⟩ 5)))
private theorem c_98 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (360448) (901120) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨-7,66⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,5⟩ ⟨1,-1⟩ ⟨200,44⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨190,58⟩ 3)))
private theorem c_99 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (344064) (901120) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨206,32⟩ 4) (.leaf ⟨1,14⟩ ⟨1,0⟩ ⟨154,18⟩ 2)) (.splitX2 (.leaf ⟨1,24⟩ ⟨0,-1⟩ ⟨144,-24⟩ 4) (.leafQ3 4))) (.splitY2 (.leafQ3 8) (.leafQ3 4)))
private theorem c_100 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (376832) (901120) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (360448) (901120) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (360448) (901120) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitY2 t_97 t_102
private theorem c_103 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (901120) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := .splitY3 t_94 t_103
private theorem c_104 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (884736) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_94 c_103
private def t_105 : TwoVarTree := .splitX3 t_89 t_104
private theorem c_105 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (327680) (884736) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_89 c_104
private def t_106 : TwoVarTree := .splitX2 t_72 t_105
private theorem c_106 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (327680) (884736) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_72 c_105
private def t_107 : TwoVarTree := .splitY3 t_55 t_106
private theorem c_107 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (327680) (851968) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_55 c_106
private def t_108 : TwoVarTree := .splitY2 t_48 t_107
private theorem c_108 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (327680) (851968) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_48 c_107

def s3_tree_31 : TwoVarTree := t_108
theorem s3_cert_31 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (327680) (851968) (65536) (65536) s3_tree_31 = true := c_108

end DualSmale
