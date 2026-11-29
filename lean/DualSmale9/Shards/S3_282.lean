import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-2,17⟩ ⟨218,10⟩ ⟨4,-7⟩ 3)))))) .skip) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨2,8⟩ ⟨200,-32⟩ ⟨1,-4⟩ 3) (.leaf ⟨2,5⟩ ⟨218,38⟩ ⟨2,-4⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,8⟩ ⟨142,10⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,4⟩ ⟨218,6⟩ ⟨1,-5⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨2,6⟩ ⟨218,-20⟩ ⟨0,-5⟩ 3) (.leaf ⟨1,4⟩ ⟨218,0⟩ ⟨0,-4⟩ 3)) (.leaf ⟨4,12⟩ ⟨218,-12⟩ ⟨3,-5⟩ 4))))) .skip))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨-1,22⟩ ⟨218,10⟩ ⟨6,-10⟩ 4) (.leaf ⟨1,15⟩ ⟨218,16⟩ ⟨5,-9⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨2,6⟩ ⟨214,-30⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,4⟩ ⟨218,-52⟩ ⟨0,-7⟩ 3)) (.leaf ⟨0,15⟩ ⟨218,16⟩ ⟨5,-10⟩ 6)))
private theorem c_1 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-491520) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,19⟩ ⟨218,-20⟩ ⟨4,-8⟩ 3)) (.leaf ⟨0,8⟩ ⟨218,4⟩ ⟨2,-7⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨136,-8⟩ ⟨2,-4⟩ 3) (.leaf ⟨0,4⟩ ⟨130,-8⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨166,0⟩ ⟨1,-4⟩ 3)))
private theorem c_2 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-491520) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-491520) (802816) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,9⟩ ⟨180,-8⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨192,-4⟩ ⟨0,-4⟩ 2)) (.leaf ⟨0,1⟩ ⟨176,-32⟩ ⟨0,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨128,-16⟩ ⟨0,-3⟩ 6)) (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨104,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨70,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨74,0⟩ ⟨0,-1⟩ 3)))
private theorem c_4 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-491520) (802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-491520) (802816) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,15⟩ ⟨218,-4⟩ ⟨7,-11⟩ 4) (.leaf ⟨3,13⟩ ⟨218,-16⟩ ⟨6,-11⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨218,46⟩ ⟨4,-7⟩ 2)) (.leaf ⟨1,4⟩ ⟨218,6⟩ ⟨3,-7⟩ 3))))
private theorem c_6 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-507904) (835584) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,7⟩ ⟨218,32⟩ ⟨4,-7⟩ 4)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,7⟩ ⟨218,58⟩ ⟨6,-10⟩ 3) (.leaf ⟨1,6⟩ ⟨208,24⟩ ⟨4,-8⟩ 3)) (.leaf ⟨0,1⟩ ⟨40,-6⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨2,7⟩ ⟨218,-12⟩ ⟨3,-8⟩ 5) (.leaf ⟨1,4⟩ ⟨172,-4⟩ ⟨2,-5⟩ 3))))
private theorem c_7 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-475136) (835584) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-491520) (835584) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,8⟩ ⟨206,8⟩ ⟨3,-5⟩ 3) (.leaf ⟨1,5⟩ ⟨218,24⟩ ⟨2,-5⟩ 2)) (.leaf ⟨1,8⟩ ⟨214,18⟩ ⟨3,-5⟩ 4)) (.splitX3 (.leaf ⟨0,4⟩ ⟨218,20⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,3⟩ ⟨200,24⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨-1,12⟩ ⟨218,-10⟩ ⟨2,-4⟩ 3) (.leaf ⟨0,6⟩ ⟨170,14⟩ ⟨2,-3⟩ 3)) (.leaf ⟨0,8⟩ ⟨170,0⟩ ⟨2,-3⟩ 5)))
private theorem c_10 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-491520) (802816) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨218,18⟩ ⟨3,-6⟩ 3)) .skip) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,12⟩ ⟨1,-5⟩ 3))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,6⟩ ⟨218,-12⟩ ⟨1,-7⟩ 2)) (.leaf ⟨2,3⟩ ⟨218,-20⟩ ⟨1,-7⟩ 3)) (.splitY2 (.leaf ⟨-1,8⟩ ⟨218,46⟩ ⟨4,-5⟩ 5) (.leaf ⟨0,6⟩ ⟨170,26⟩ ⟨3,-4⟩ 3))))
private theorem c_11 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-491520) (835584) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-491520) (819200) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨208,-24⟩ ⟨1,-4⟩ 4) (.splitX3 (.leaf ⟨0,5⟩ ⟨154,2⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,6⟩ ⟨140,-24⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨78,-16⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨0,2⟩ ⟨218,-10⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨72,12⟩ ⟨1,-2⟩ 4))))
private theorem c_13 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-491520) (819200) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨68,-24⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,4⟩ ⟨218,24⟩ ⟨3,-5⟩ 5)) (.leaf ⟨0,1⟩ ⟨80,-16⟩ ⟨0,-1⟩ 6))
private theorem c_14 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-491520) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-491520) (819200) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-491520) (819200) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitY2 t_0 t_17
private theorem c_18 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-491520) (819200) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_0 c_17
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-7,55⟩ ⟨214,28⟩ ⟨10,-12⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-425984) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨76,0⟩ ⟨-25,-195⟩ ⟨-13,-10⟩ 8) (.leaf ⟨-2,22⟩ ⟨208,8⟩ ⟨3,-9⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,9⟩ ⟨180,24⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,9⟩ ⟨196,20⟩ ⟨3,-8⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨156,-16⟩ ⟨-1,-6⟩ 3) (.leaf ⟨1,2⟩ ⟨160,-16⟩ ⟨-1,-5⟩ 3))))
private theorem c_20 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-425984) (802816) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,14⟩ ⟨192,-20⟩ ⟨2,-7⟩ 3)) (.splitX2 (.leaf ⟨1,9⟩ ⟨140,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,5⟩ ⟨128,14⟩ ⟨1,-4⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨124,0⟩ ⟨1,-4⟩ 3) (.leaf ⟨2,4⟩ ⟨120,-8⟩ ⟨1,-4⟩ 3)) (.leaf ⟨3,20⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_21 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-425984) (802816) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-425984) (802816) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-425984) (802816) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨50,4⟩ ⟨1,-2⟩ 5))))))
private theorem c_24 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-425984) (835584) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-425984) (819200) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,60⟩ ⟨214,2⟩ ⟨9,-12⟩ 4))) (.splitX3 (.splitX2 .skip (.leaf ⟨-7,51⟩ ⟨218,26⟩ ⟨9,-10⟩ 4)) (.splitX2 (.leaf ⟨2,25⟩ ⟨192,0⟩ ⟨3,-6⟩ 3) (.leaf ⟨4,28⟩ ⟨200,-16⟩ ⟨3,-6⟩ 3))))
private theorem c_26 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-425984) (802816) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨70,-8⟩ ⟨-10,-218⟩ ⟨-12,-9⟩ 3) (.leaf ⟨3,10⟩ ⟨148,-12⟩ ⟨1,-4⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨6,25⟩ ⟨218,-18⟩ ⟨4,-7⟩ 3) (.leaf ⟨2,7⟩ ⟨154,10⟩ ⟨1,-4⟩ 2)) (.splitX2 (.leaf ⟨3,6⟩ ⟨164,0⟩ ⟨1,-4⟩ 3) (.leaf ⟨3,6⟩ ⟨188,-4⟩ ⟨1,-4⟩ 2))))
private theorem c_27 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-425984) (802816) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-425984) (802816) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,8⟩ ⟨154,-18⟩ ⟨0,-5⟩ 4) (.splitX2 (.leaf ⟨1,5⟩ ⟨152,-16⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨75,-16⟩ ⟨0,-2⟩ 2))) (.splitX3 (.leaf ⟨2,3⟩ ⟨214,-16⟩ ⟨0,-5⟩ 4) (.leaf ⟨2,7⟩ ⟨172,-16⟩ ⟨0,-3⟩ 3)))
private theorem c_29 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-425984) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨126,-16⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,5⟩ ⟨172,16⟩ ⟨1,-3⟩ 2)) (.leaf ⟨4,12⟩ ⟨51,-12⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨2,4⟩ ⟨172,-2⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨0,-1⟩ 3)))
private theorem c_30 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-425984) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-425984) (802816) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-425984) (802816) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,8⟩ ⟨212,12⟩ ⟨3,-6⟩ 2))) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨154,48⟩ ⟨2,-5⟩ 2)) (.splitX2 (.leaf ⟨1,8⟩ ⟨218,14⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,3⟩ ⟨134,0⟩ ⟨1,-3⟩ 3)))))
private theorem c_33 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-442368) (835584) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,11⟩ ⟨200,16⟩ ⟨2,-5⟩ 8)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,8⟩ ⟨184,32⟩ ⟨3,-6⟩ 4)) (.splitX2 (.leaf ⟨0,4⟩ ⟨62,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,4⟩ ⟨80,16⟩ ⟨1,-2⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨2,8⟩ ⟨218,28⟩ ⟨3,-7⟩ 3) (.leaf ⟨4,10⟩ ⟨218,-24⟩ ⟨2,-7⟩ 2)) (.leaf ⟨1,3⟩ ⟨164,0⟩ ⟨1,-4⟩ 5))))
private theorem c_34 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-409600) (835584) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-425984) (835584) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-425984) (819200) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX2 t_25 t_36
private theorem c_37 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-425984) (819200) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_25 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,7⟩ ⟨122,4⟩ ⟨2,-5⟩ 3) (.leaf ⟨-2,12⟩ ⟨194,32⟩ ⟨2,-5⟩ 2)) (.leaf ⟨-1,9⟩ ⟨120,14⟩ ⟨1,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-2,6⟩ ⟨70,6⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,3⟩ ⟨56,0⟩ ⟨1,-3⟩ 8))))
private theorem c_38 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-425984) (819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨16,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨69,0⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨172,24⟩ ⟨4,-9⟩ 4) (.leaf ⟨3,13⟩ ⟨200,-8⟩ ⟨4,-9⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨150,-16⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨78,-26⟩ ⟨-1,-3⟩ 4))))
private theorem c_39 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-425984) (819200) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-425984) (819200) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,5⟩ ⟨190,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,8⟩ ⟨210,2⟩ ⟨2,-7⟩ 3)) (.splitX2 (.leaf ⟨0,5⟩ ⟨144,0⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,5⟩ ⟨174,0⟩ ⟨1,-6⟩ 3))))
private theorem c_41 : checkTwoVarTree true (311296) (860160) (16384) (8192) (-425984) (819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨0,-3⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨218,36⟩ ⟨4,-9⟩ 2) (.leaf ⟨1,2⟩ ⟨160,0⟩ ⟨1,-5⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-20⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-3⟩ 3))))
private theorem c_42 : checkTwoVarTree true (311296) (876544) (16384) (8192) (-425984) (819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-425984) (819200) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-425984) (819200) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨77,0⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨0,4⟩ ⟨110,12⟩ ⟨2,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨0,-5⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨46,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨77,0⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-8⟩ ⟨0,-5⟩ 2))))
private theorem c_45 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨112,12⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨168,-32⟩ ⟨-1,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨0,-3⟩ 8))
private theorem c_46 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-425984) (819200) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨60,-2⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨0,-3⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨138,58⟩ ⟨3,-4⟩ 3) (.leaf ⟨1,8⟩ ⟨208,12⟩ ⟨3,-6⟩ 2)) (.leaf ⟨1,2⟩ ⟨166,-30⟩ ⟨0,-5⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨188,-16⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨188,-12⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨0,-3⟩ 3))))
private theorem c_49 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-425984) (819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨102,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨1,-2⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨76,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨154,4⟩ ⟨1,-3⟩ 2))))
private theorem c_50 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-425984) (819200) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-425984) (819200) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-48⟩ ⟨0,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨64,-6⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 7))
private theorem c_52 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-425984) (819200) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-425984) (819200) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY2 t_37 t_54
private theorem c_55 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-425984) (819200) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_37 c_54
private def t_56 : TwoVarTree := .splitX3 t_18 t_55
private theorem c_56 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_18 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-491520) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-2,7⟩ ⟨154,-2⟩ ⟨3,-7⟩ 3) (.leaf ⟨1,4⟩ ⟨218,0⟩ ⟨3,-9⟩ 2)))))) .skip)
private theorem c_58 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-491520) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨202,34⟩ ⟨4,-5⟩ 3)) .skip) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨214,-40⟩ ⟨0,-4⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨218,18⟩ ⟨5,-7⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨208,20⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,2⟩ ⟨218,-16⟩ ⟨2,-7⟩ 4)) (.splitY2 (.leaf ⟨2,4⟩ ⟨218,-6⟩ ⟨3,-6⟩ 5) (.leaf ⟨0,4⟩ ⟨152,8⟩ ⟨2,-3⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨210,4⟩ ⟨1,-4⟩ 4)) .skip)))))
private theorem c_59 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-491520) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-491520) (884736) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-491520) (884736) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,9⟩ ⟨214,4⟩ ⟨3,-6⟩ 2))) .skip)))) .skip))
private theorem c_62 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-425984) (884736) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,8⟩ ⟨218,-12⟩ ⟨2,-11⟩ 3)))))
private theorem c_63 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-425984) (868352) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,4⟩ ⟨218,-32⟩ ⟨-1,-12⟩ 3) (.leaf ⟨0,2⟩ ⟨50,4⟩ ⟨1,-3⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨-1,4⟩ ⟨114,-2⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨72,4⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨116,4⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨124,-4⟩ ⟨-1,-3⟩ 3))))
private theorem c_64 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-425984) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨196,0⟩ ⟨3,-9⟩ 3) (.leaf ⟨2,7⟩ ⟨218,-16⟩ ⟨3,-10⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨62,6⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,4⟩ ⟨166,-12⟩ ⟨1,-7⟩ 2))) (.splitX3 (.leaf ⟨0,2⟩ ⟨82,2⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨150,-16⟩ ⟨-1,-3⟩ 5)))
private theorem c_65 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-425984) (868352) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-425984) (868352) (32768) (16384) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-425984) (868352) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨126,0⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨150,16⟩ ⟨2,-7⟩ 3))))))
private theorem c_68 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-425984) (901120) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-425984) (884736) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,11⟩ ⟨188,16⟩ ⟨4,-7⟩ 4))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨112,24⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨164,0⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,4⟩ ⟨66,0⟩ ⟨1,-2⟩ 3))))
private theorem c_70 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-425984) (868352) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,8⟩ ⟨218,74⟩ ⟨5,-5⟩ 3)) (.splitX2 (.leaf ⟨1,6⟩ ⟨218,32⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,2⟩ ⟨66,2⟩ ⟨1,-2⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨218,-8⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,3⟩ ⟨154,22⟩ ⟨2,-4⟩ 2)) (.leaf ⟨0,4⟩ ⟨170,8⟩ ⟨2,-5⟩ 3)))
private theorem c_71 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-425984) (868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-425984) (868352) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨82,0⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨0,-3⟩ 3)) (.splitX3 (.leaf ⟨1,2⟩ ⟨212,-26⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨0,-3⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨98,10⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨168,-32⟩ ⟨0,-3⟩ 5)))
private theorem c_73 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-425984) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-425984) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨210,-20⟩ ⟨2,-7⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨150,-2⟩ ⟨1,-4⟩ 3)) (.leaf ⟨2,4⟩ ⟨212,12⟩ ⟨4,-7⟩ 5)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨107,7⟩ ⟨2,-4⟩ 5)) .skip)) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-4,12⟩ ⟨184,28⟩ ⟨3,-4⟩ 3))) (.leaf ⟨0,2⟩ ⟨204,-8⟩ ⟨1,-7⟩ 6)) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,14⟩ ⟨1,-6⟩ 5) (.leaf ⟨0,2⟩ ⟨146,6⟩ ⟨2,-5⟩ 3)))))
private theorem c_75 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-425984) (901120) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-425984) (884736) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-425984) (884736) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := .splitY2 t_62 t_77
private theorem c_78 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-425984) (884736) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_62 c_77
private def t_79 : TwoVarTree := .splitX3 t_61 t_78
private theorem c_79 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-458752) (884736) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_61 c_78
private def t_80 : TwoVarTree := .splitY3 t_56 t_79
private theorem c_80 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-458752) (851968) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_56 c_79

def s3_tree_282 : TwoVarTree := t_80
theorem s3_cert_282 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-458752) (851968) (65536) (65536) s3_tree_282 = true := c_80

end DualSmale
