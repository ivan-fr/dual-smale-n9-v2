import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_0 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (294912) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,-127⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 3) (.splitY3 (.leaf ⟨8,47⟩ ⟨0,0⟩ ⟨80,-4⟩ 3) (.leaf ⟨9,61⟩ ⟨0,0⟩ ⟨118,-12⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (360448) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨4,-31⟩ 3) (.leaf ⟨-2,16⟩ ⟨0,0⟩ ⟨36,5⟩ 4))) (.splitX3 (.leaf ⟨1,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨18,-157⟩ 3) (.leaf ⟨-7,64⟩ ⟨0,0⟩ ⟨146,16⟩ 4))))
private theorem c_3 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (360448) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (835584) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (327680) (819200) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 3) (.splitY3 (.leaf ⟨11,63⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) (.leaf ⟨5,32⟩ ⟨0,0⟩ ⟨76,-8⟩ 5))) .skip))))
private theorem c_7 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (327680) (819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (327680) (819200) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_9 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-128⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,-128⟩ 2) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,-32⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (294912) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,5⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨5,-128⟩ ⟨128,0⟩ 3))) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 2) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨3,11⟩ 4) (.leaf ⟨0,0⟩ ⟨11,-61⟩ ⟨126,6⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (294912) (835584) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,-128⟩ 2) (.splitY3 (.leaf ⟨18,0⟩ ⟨0,0⟩ ⟨1,-45⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,-95⟩ 4)))
private theorem c_12 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (294912) (835584) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (294912) (835584) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (835584) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY3 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (819200) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,46⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 2) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-4⟩ ⟨1,3⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨11,176⟩ 3))))) (.splitX3 (.leaf ⟨4,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 3))))
private theorem c_16 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (802816) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,63⟩ ⟨0,0⟩ ⟨140,8⟩ 3) (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨5,-192⟩ 5)) (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨14,-185⟩ 4) (.splitY2 (.leaf ⟨0,3⟩ ⟨3,-3⟩ ⟨212,90⟩ 3) (.leaf ⟨1,2⟩ ⟨2,-6⟩ ⟨212,84⟩ 6))))
private theorem c_17 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (360448) (835584) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨11,-180⟩ 3) (.leaf ⟨0,49⟩ ⟨0,0⟩ ⟨132,2⟩ 5)) (.splitY3 (.leaf ⟨80,8⟩ ⟨0,0⟩ ⟨30,-187⟩ 4) (.splitY2 (.leaf ⟨1,2⟩ ⟨-1,-5⟩ ⟨218,4⟩ 4) (.leaf ⟨1,2⟩ ⟨-1,-5⟩ ⟨218,4⟩ 4))))
private theorem c_18 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (360448) (835584) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (360448) (835584) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨-1,48⟩ ⟨0,0⟩ ⟨126,12⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨3,184⟩ 5) (.leaf ⟨64,8⟩ ⟨0,0⟩ ⟨21,-192⟩ 3))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨4,35⟩ 4) (.leaf ⟨0,0⟩ ⟨3,-48⟩ ⟨122,6⟩ 5)))) (.splitY3 (.splitY2 (.leaf ⟨-7,48⟩ ⟨0,0⟩ ⟨126,24⟩ 4) (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨-1,-4⟩ ⟨200,-28⟩ 5))) (.leaf ⟨1,3⟩ ⟨0,-2⟩ ⟨93,-18⟩ 3)))
private theorem c_20 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-182⟩ 5) (.splitY2 (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨142,16⟩ 4) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨98,18⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨6,21⟩ ⟨0,-1⟩ ⟨134,-28⟩ 4) (.leaf ⟨4,9⟩ ⟨1,-2⟩ ⟨204,-72⟩ 5)) (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨212,40⟩ 3)))
private theorem c_21 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (360448) (835584) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (835584) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_16 t_23
private theorem c_24 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (819200) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitX3 t_15 t_24
private theorem c_25 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_15 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_26 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (802816) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,-64⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 2) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 4)))
private theorem c_27 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (294912) (835584) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 2) (.splitY3 (.leaf ⟨8,65⟩ ⟨0,0⟩ ⟨168,-16⟩ 3) (.leafQ3 6))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3) (.splitY3 (.leaf ⟨9,65⟩ ⟨0,0⟩ ⟨176,-16⟩ 4) (.leafQ3 5))))
private theorem c_28 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (294912) (835584) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (835584) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (819200) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨6,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 4))))
private theorem c_31 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (802816) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨13,-183⟩ 3) (.leaf ⟨2,4⟩ ⟨0,-3⟩ ⟨154,-4⟩ 3)) (.splitY3 (.leaf ⟨-5,64⟩ ⟨0,0⟩ ⟨152,18⟩ 4) (.leaf ⟨1,4⟩ ⟨-1,-4⟩ ⟨218,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨3,-37⟩ 4) (.leaf ⟨5,13⟩ ⟨1,-3⟩ ⟨216,-32⟩ 4)) (.splitY3 (.leaf ⟨1,10⟩ ⟨0,-3⟩ ⟨218,40⟩ 4) (.leaf ⟨3,9⟩ ⟨0,-3⟩ ⟨218,0⟩ 3))))
private theorem c_32 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (360448) (835584) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,49⟩ ⟨0,0⟩ ⟨142,2⟩ 5) (.leafQ3 4)) (.splitY3 (.leaf ⟨2,3⟩ ⟨-1,-4⟩ ⟨212,-44⟩ 3) (.leaf ⟨1,2⟩ ⟨-1,-4⟩ ⟨212,-36⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨1,11⟩ ⟨1,-3⟩ ⟨212,-4⟩ 6) (.leaf ⟨4,5⟩ ⟨1,-4⟩ ⟨216,-46⟩ 4)) (.splitY3 (.leaf ⟨3,11⟩ ⟨2,-3⟩ ⟨218,-18⟩ 4) (.leaf ⟨3,5⟩ ⟨1,-3⟩ ⟨212,-8⟩ 4))))
private theorem c_33 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (360448) (835584) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (835584) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (819200) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX2 t_25 t_36
private theorem c_37 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (327680) (819200) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_25 c_36
private def t_38 : TwoVarTree := .splitY2 t_8 t_37
private theorem c_38 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (819200) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_8 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3) (.splitY3 (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨126,-2⟩ 3) (.leaf ⟨2,33⟩ ⟨0,0⟩ ⟨80,0⟩ 4))) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 3) (.splitY3 (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨62,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨0,-2⟩ ⟨109,29⟩ 5))))
private theorem c_39 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (294912) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-36⟩ 4) (.leaf ⟨-3,24⟩ ⟨0,-1⟩ ⟨136,8⟩ 4)) (.splitY3 (.leaf ⟨5,65⟩ ⟨0,0⟩ ⟨152,-8⟩ 3) (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨104,-24⟩ 7)))
private theorem c_40 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (294912) (868352) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-3,65⟩ ⟨0,0⟩ ⟨148,0⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨218,56⟩ 4) (.leaf ⟨-1,4⟩ ⟨0,-1⟩ ⟨90,16⟩ 4))) (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨3,-188⟩ 4) (.leaf ⟨3,24⟩ ⟨0,-1⟩ ⟨164,-32⟩ 4)))
private theorem c_41 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (294912) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (294912) (868352) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (294912) (868352) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-2,4⟩ ⟨1,-1⟩ ⟨146,82⟩ 4) (.leafQ3 4)) (.splitY3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨210,82⟩ 5) (.leafQ3 4))) (.splitX3 (.splitY3 (.leaf ⟨-3,40⟩ ⟨1,0⟩ ⟨132,0⟩ 6) .skip) .skip))
private theorem c_44 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (294912) (901120) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨146,60⟩ 3) (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨128,-32⟩ 4))) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨-2,7⟩ ⟨1,-1⟩ ⟨166,48⟩ 4)) (.splitY3 (.leafQ3 4) (.leaf ⟨1,7⟩ ⟨1,-1⟩ ⟨150,-16⟩ 4))))
private theorem c_45 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (294912) (901120) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (294912) (901120) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (294912) (884736) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-3,64⟩ ⟨0,0⟩ ⟨140,4⟩ 4) (.leaf ⟨-2,33⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitY3 (.leaf ⟨-9,64⟩ ⟨0,0⟩ ⟨144,16⟩ 5) (.splitY2 (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨128,-44⟩ 7) (.leaf ⟨3,4⟩ ⟨0,-1⟩ ⟨124,-52⟩ 4)))) (.splitX3 (.splitY3 (.leaf ⟨1,8⟩ ⟨1,-2⟩ ⟨218,34⟩ 3) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨1,-2⟩ ⟨218,42⟩ 3))) (.splitY3 (.leaf ⟨-8,65⟩ ⟨0,0⟩ ⟨144,10⟩ 5) .skip)))
private theorem c_48 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (360448) (868352) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-3,49⟩ ⟨0,0⟩ ⟨126,4⟩ 5) (.splitY2 (.leaf ⟨-1,24⟩ ⟨0,-1⟩ ⟨152,-4⟩ 4) (.leafQ3 3))) (.splitY3 (.splitY2 (.leaf ⟨4,23⟩ ⟨0,-1⟩ ⟨150,-26⟩ 5) (.leaf ⟨4,23⟩ ⟨0,-1⟩ ⟨152,-32⟩ 4)) (.leafQ3 8)))
private theorem c_49 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (360448) (868352) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,50⟩ ⟨0,0⟩ ⟨132,0⟩ 7) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨218,84⟩ 5)) (.splitY3 (.leaf ⟨5,7⟩ ⟨0,-1⟩ ⟨128,-58⟩ 7) (.splitY2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_50 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (360448) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (360448) (868352) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (868352) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-3,24⟩ ⟨1,0⟩ ⟨160,18⟩ 4) (.leafQ3 4)) (.leaf ⟨-1,11⟩ ⟨1,0⟩ ⟨118,16⟩ 8)) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨140,40⟩ 5))) .skip)
private theorem c_53 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (360448) (901120) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,7⟩ ⟨0,-1⟩ ⟨140,-56⟩ 5) (.leaf ⟨3,8⟩ ⟨0,-1⟩ ⟨156,-44⟩ 4)) (.splitY3 (.leaf ⟨1,7⟩ ⟨0,-1⟩ ⟨132,-18⟩ 5) (.leaf ⟨1,8⟩ ⟨0,-1⟩ ⟨156,-36⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨4,7⟩ ⟨0,-1⟩ ⟨140,-60⟩ 4) (.leaf ⟨4,8⟩ ⟨1,-1⟩ ⟨176,-32⟩ 5)) (.splitY3 (.leaf ⟨2,7⟩ ⟨1,-1⟩ ⟨200,-2⟩ 4) (.leaf ⟨1,4⟩ ⟨1,-1⟩ ⟨206,10⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (360448) (901120) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (901120) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (360448) (884736) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitX3 t_47 t_56
private theorem c_57 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (327680) (884736) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_47 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨-1,-108⟩ 3) (.leaf ⟨1,8⟩ ⟨1,-3⟩ ⟨218,36⟩ 3)) (.splitY3 (.leaf ⟨0,10⟩ ⟨1,-3⟩ ⟨218,54⟩ 3) (.leaf ⟨2,6⟩ ⟨0,-3⟩ ⟨218,8⟩ 3))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,8⟩ ⟨1,-3⟩ ⟨218,40⟩ 2) .skip) .skip) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,10⟩ ⟨0,-3⟩ ⟨218,0⟩ 3) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨3,10⟩ ⟨1,-1⟩ ⟨156,-10⟩ 4)) .skip)) .skip)) .skip))
private theorem c_58 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (327680) (884736) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (327680) (884736) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 2) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-3,-112⟩ 6)) (.splitY3 (.leaf ⟨3,24⟩ ⟨0,-1⟩ ⟨140,-24⟩ 4) (.leaf ⟨2,41⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-46⟩ 4) (.leafQ3 3)) (.splitY3 (.leafQ3 6) (.leafQ3 3))))
private theorem c_60 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (294912) (868352) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-62⟩ ⟨132,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-21⟩ ⟨52,-4⟩ 6)) (.splitY3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨-5,-188⟩ 4) (.splitX3 (.leaf ⟨0,5⟩ ⟨1,-2⟩ ⟨204,-16⟩ 3) (.leaf ⟨1,13⟩ ⟨0,-1⟩ ⟨136,-28⟩ 2)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨6,-61⟩ ⟨132,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨3,80⟩ 7))))
private theorem c_61 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (278528) (868352) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨11,188⟩ 4) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-7,-104⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨32,-4⟩ ⟨13,76⟩ 5))) (.leaf ⟨1,7⟩ ⟨0,-1⟩ ⟨106,-32⟩ 4))
private theorem c_62 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (311296) (868352) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (294912) (868352) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨28,0⟩ ⟨0,0⟩ ⟨-5,-100⟩ 7) (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨154,-8⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨1,-4⟩ ⟨212,12⟩ 5) (.leaf ⟨1,3⟩ ⟨1,-4⟩ ⟨212,-32⟩ 7)) (.leaf ⟨2,15⟩ ⟨0,-1⟩ ⟨142,-42⟩ 5)))
private theorem c_64 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (294912) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (294912) (868352) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (868352) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨214,16⟩ 4)) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨112,-34⟩ 4) (.leaf ⟨1,8⟩ ⟨0,-1⟩ ⟨136,-48⟩ 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_67 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (294912) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,12⟩ ⟨1,-1⟩ ⟨168,-18⟩ 4) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨3,-3⟩ ⟨92,48⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨0,1⟩ ⟨3,-3⟩ ⟨114,60⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨-1,6⟩ ⟨1,-2⟩ ⟨154,-12⟩ 3) (.leaf ⟨-1,8⟩ ⟨1,-2⟩ ⟨218,-36⟩ 3)))))
private theorem c_68 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (278528) (901120) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.leaf ⟨1,7⟩ ⟨0,-1⟩ ⟨120,-44⟩ 5) (.splitY2 (.leaf ⟨1,14⟩ ⟨0,-1⟩ ⟨176,-40⟩ 3) (.leaf ⟨1,13⟩ ⟨0,-1⟩ ⟨176,-56⟩ 4)))
private theorem c_69 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (311296) (901120) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (294912) (901120) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨214,-38⟩ 6) (.leafQ3 6)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨212,-48⟩ 4)))
private theorem c_71 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (294912) (901120) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (294912) (901120) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (901120) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitY3 t_66 t_73
private theorem c_74 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (294912) (884736) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_66 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨4,7⟩ ⟨0,-1⟩ ⟨120,-58⟩ 5)) (.splitY3 (.leaf ⟨-1,4⟩ ⟨2,-2⟩ ⟨214,88⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-4⟩ ⟨218,84⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨154,32⟩ 3) (.leaf ⟨0,3⟩ ⟨0,-3⟩ ⟨198,52⟩ 5)) (.splitY3 (.leafQ3 5) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨212,76⟩ 4))))
private theorem c_75 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (360448) (868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,6⟩ ⟨1,-2⟩ ⟨214,-60⟩ 4) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨3,-23⟩ ⟨136,24⟩ 8))) (.leaf ⟨2,3⟩ ⟨-1,-2⟩ ⟨148,-58⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨0,-4⟩ ⟨212,-36⟩ 3) (.leaf ⟨-1,17⟩ ⟨0,-1⟩ ⟨138,-10⟩ 5)) (.splitY2 (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨212,60⟩ 4) (.leafQ3 4))))
private theorem c_76 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (360448) (868352) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨-1,-3⟩ ⟨212,-76⟩ 4) (.leaf ⟨0,2⟩ ⟨1,-3⟩ ⟨154,28⟩ 4)) (.leafQ3 5))
private theorem c_77 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (360448) (868352) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (360448) (868352) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (868352) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_80 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (360448) (901120) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,4⟩ ⟨1,-2⟩ ⟨218,-84⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-3⟩ ⟨216,10⟩ 3)) (.leaf ⟨2,1⟩ ⟨1,-2⟩ ⟨212,-84⟩ 4)) (.splitY3 (.leaf ⟨-1,8⟩ ⟨0,-1⟩ ⟨140,-18⟩ 5) (.leaf ⟨1,2⟩ ⟨-1,-2⟩ ⟨212,-84⟩ 7))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_81 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (360448) (901120) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (901120) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY3 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (360448) (884736) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitX3 t_74 t_83
private theorem c_84 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_74 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,24⟩ ⟨1,-1⟩ ⟨156,8⟩ 4) (.leaf ⟨1,6⟩ ⟨2,-3⟩ ⟨218,2⟩ 4)) (.splitY3 (.leaf ⟨0,4⟩ ⟨1,-3⟩ ⟨218,36⟩ 3) (.leaf ⟨1,4⟩ ⟨1,-3⟩ ⟨218,44⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨0,24⟩ ⟨1,-1⟩ ⟨124,0⟩ 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,4⟩ ⟨0,-2⟩ ⟨109,-4⟩ 3) (.leafQ3 4))))
private theorem c_85 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (294912) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 7) (.leaf ⟨-1,7⟩ ⟨1,-2⟩ ⟨188,16⟩ 5)) (.leafQ3 7)) (.splitX3 (.leafQ3 5) (.leafQ3 5)))
private theorem c_86 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (294912) (868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (868352) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 4) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_88 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (901120) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (294912) (884736) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,4⟩ ⟨0,-3⟩ ⟨154,0⟩ 2) (.leafQ3 4)) (.splitY3 (.leaf ⟨4,8⟩ ⟨1,-3⟩ ⟨218,-2⟩ 2) (.leaf ⟨2,5⟩ ⟨1,-3⟩ ⟨218,48⟩ 2))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨184,0⟩ 5)) (.leafQ3 4)) (.splitY3 (.leafQ3 7) .skip)))
private theorem c_90 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (360448) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_91 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (360448) (868352) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (868352) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_93 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (901120) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (360448) (884736) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitX2 t_84 t_95
private theorem c_96 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (327680) (884736) (65536) (32768) t_96 = true := combine_splitX2 (by decide) c_84 c_95
private def t_97 : TwoVarTree := .splitY2 t_59 t_96
private theorem c_97 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (884736) (65536) (32768) t_97 = true := combine_splitY2 (by decide) c_59 c_96
private def t_98 : TwoVarTree := .splitY3 t_38 t_97
private theorem c_98 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (851968) (65536) (65536) t_98 = true := combine_splitY3 (by decide) c_38 c_97

def s3_tree_125 : TwoVarTree := t_98
theorem s3_cert_125 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (851968) (65536) (65536) s3_tree_125 = true := c_98

end DualSmale
