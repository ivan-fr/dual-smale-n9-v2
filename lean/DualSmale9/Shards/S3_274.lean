import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨-5,87⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-1,65⟩ ⟨218,6⟩ ⟨9,-12⟩ 3)))))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨-18,-127⟩ ⟨0,0⟩ 5)))))
private theorem c_1 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-458752) (720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_2 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-458752) (688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-3,60⟩ ⟨218,0⟩ ⟨9,-12⟩ 3)))) (.splitY3 (.leaf ⟨1,32⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨4,45⟩ ⟨218,-4⟩ ⟨9,-12⟩ 4)) (.splitX2 (.leaf ⟨3,23⟩ ⟨172,-16⟩ ⟨3,-6⟩ 3) (.leaf ⟨3,23⟩ ⟨196,-16⟩ ⟨3,-6⟩ 2)))))
private theorem c_3 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-491520) (753664) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-2,31⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.splitX2 (.leaf ⟨-7,55⟩ ⟨212,20⟩ ⟨9,-10⟩ 3) (.leaf ⟨70,0⟩ ⟨1,-216⟩ ⟨-12,-10⟩ 3)))) (.splitY3 (.leaf ⟨3,20⟩ ⟨60,-8⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨3,21⟩ ⟨218,-14⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,4⟩ ⟨154,16⟩ ⟨1,-4⟩ 2)) (.leaf ⟨4,12⟩ ⟨218,-16⟩ ⟨2,-7⟩ 3))))
private theorem c_4 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-491520) (753664) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-491520) (753664) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨-19,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨6,41⟩ ⟨144,-20⟩ ⟨0,0⟩ 5)))
private theorem c_6 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-425984) (753664) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-458752) (753664) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-458752) (720896) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-458752) (720896) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_10 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-458752) (688128) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨-14,-127⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨2,21⟩ ⟨154,0⟩ ⟨3,-4⟩ 3) (.leaf ⟨64,0⟩ ⟨8,-217⟩ ⟨-11,-8⟩ 2)))))
private theorem c_11 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-491520) (753664) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,45⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨-9,64⟩ ⟨186,36⟩ ⟨9,-8⟩ 3) (.leaf ⟨2,27⟩ ⟨202,16⟩ ⟨3,-3⟩ 3)))) (.splitY3 (.leaf ⟨6,13⟩ ⟨212,-38⟩ ⟨0,-4⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨72,0⟩ ⟨-11,-218⟩ ⟨-13,-8⟩ 5) (.leaf ⟨1,24⟩ ⟨218,20⟩ ⟨4,-4⟩ 2)) (.leaf ⟨5,17⟩ ⟨218,-16⟩ ⟨2,-5⟩ 3))))
private theorem c_12 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-491520) (753664) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-491520) (753664) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨7,62⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 2)))
private theorem c_14 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-425984) (753664) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-458752) (753664) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-458752) (720896) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_17 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-458752) (688128) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,48⟩ ⟨124,-14⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,59⟩ ⟨218,2⟩ ⟨9,-12⟩ 4) (.leaf ⟨2,16⟩ ⟨192,0⟩ ⟨1,-3⟩ 4)) (.leaf ⟨2,24⟩ ⟨204,0⟩ ⟨3,-4⟩ 7))) (.splitY3 (.leaf ⟨2,41⟩ ⟨148,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,6⟩ ⟨218,32⟩ ⟨1,-4⟩ 5) (.leaf ⟨1,3⟩ ⟨184,-32⟩ ⟨0,-3⟩ 3))))
private theorem c_18 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-491520) (753664) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,12⟩ ⟨168,-16⟩ ⟨1,-2⟩ 4) (.splitX3 (.leaf ⟨3,7⟩ ⟨212,-18⟩ ⟨0,-4⟩ 4) (.leaf ⟨3,7⟩ ⟨184,-18⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨3,5⟩ ⟨214,-20⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-16⟩ ⟨0,-1⟩ 4))))
private theorem c_19 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-491520) (753664) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-491520) (753664) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨172,-32⟩ ⟨0,-3⟩ 7)) (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3))
private theorem c_21 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-425984) (753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-458752) (753664) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_17 t_22
private theorem c_23 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-458752) (720896) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitY2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-458752) (720896) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitX2 t_9 t_24
private theorem c_25 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-458752) (720896) (65536) (65536) t_25 = true := combine_splitX2 (by decide) c_9 c_24
private def t_26 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_26 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-327680) (720896) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-393216) (720896) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_0 t_27
private theorem c_28 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-393216) (655360) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_0 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-393216) (589824) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_30 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-458752) (688128) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,41⟩ ⟨144,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨216,-62⟩ ⟨0,-7⟩ 3) (.leaf ⟨3,22⟩ ⟨192,-40⟩ ⟨0,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨168,-16⟩ ⟨0,-4⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨2,6⟩ ⟨214,-58⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨140,-28⟩ ⟨-1,-2⟩ 4))))
private theorem c_31 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-491520) (753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,9⟩ ⟨134,0⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨2,3⟩ ⟨130,-12⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨60,-4⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨78,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,5⟩ ⟨212,-8⟩ ⟨1,-4⟩ 5)))
private theorem c_32 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-491520) (753664) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,26⟩ ⟨116,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨-1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨156,-32⟩ ⟨-1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨0,-1⟩ 3)))
private theorem c_34 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-425984) (753664) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-458752) (753664) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-458752) (720896) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-44⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨70,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,5⟩ ⟨176,-40⟩ ⟨0,0⟩ 2))
private theorem c_37 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-458752) (688128) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-40⟩ ⟨0,-3⟩ 2) (.leaf ⟨1,6⟩ ⟨88,-16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨0,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨-1,-1⟩ 3))) (.splitX2 (.leaf ⟨1,6⟩ ⟨102,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨-1,-1⟩ 3)))
private theorem c_38 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-458752) (753664) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-458752) (720896) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-458752) (720896) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-84⟩ ⟨-1,-1⟩ 3) (.leaf ⟨3,12⟩ ⟨176,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,11⟩ ⟨192,-20⟩ ⟨0,0⟩ 3))
private theorem c_41 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-458752) (688128) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨104,-2⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,6⟩ ⟨214,4⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨78,-8⟩ ⟨0,-1⟩ 3))) (.leaf ⟨5,24⟩ ⟨142,-20⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨2,9⟩ ⟨218,18⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨120,-8⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨3,12⟩ ⟨104,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨136,-32⟩ ⟨0,-1⟩ 4)))
private theorem c_42 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-458752) (753664) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-458752) (720896) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨7,-63⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨136,-60⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_44 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-458752) (720896) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-458752) (720896) (65536) (65536) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_40 t_45
private theorem c_46 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-458752) (720896) (65536) (65536) t_46 = true := combine_splitX2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨3,15⟩ ⟨144,-16⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-327680) (720896) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-393216) (720896) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_29 t_48
private theorem c_49 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-393216) (655360) (131072) (131072) t_49 = true := combine_splitY3 (by decide) c_29 c_48
private def t_50 : TwoVarTree := .splitY2 t_28 t_49
private theorem c_50 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-393216) (655360) (131072) (131072) t_50 = true := combine_splitY2 (by decide) c_28 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-393216) (589824) (131072) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_52 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-458752) (688128) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,15⟩ ⟨212,36⟩ ⟨1,-3⟩ 4) (.splitX3 (.leaf ⟨2,25⟩ ⟨218,6⟩ ⟨3,-4⟩ 4) (.leaf ⟨6,18⟩ ⟨216,-14⟩ ⟨1,-4⟩ 3))) (.splitY3 (.leaf ⟨5,11⟩ ⟨188,-20⟩ ⟨1,-2⟩ 5) (.leaf ⟨3,8⟩ ⟨154,8⟩ ⟨1,-3⟩ 5)))
private theorem c_53 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-491520) (753664) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨116,-16⟩ ⟨0,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨2,15⟩ ⟨218,22⟩ ⟨1,-4⟩ 2) (.leaf ⟨2,16⟩ ⟨210,30⟩ ⟨1,-2⟩ 3)) (.leaf ⟨3,9⟩ ⟨200,16⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-8⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨2,8⟩ ⟨214,20⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨100,-32⟩ ⟨0,-1⟩ 3))))
private theorem c_54 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-491520) (753664) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-491520) (753664) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨11,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_56 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-425984) (753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-458752) (753664) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-458752) (720896) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨32,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,7⟩ ⟨72,-4⟩ ⟨0,0⟩ 3))
private theorem c_59 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-458752) (688128) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨120,-12⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,9⟩ ⟨218,-14⟩ ⟨1,-4⟩ 3)) (.leaf ⟨4,9⟩ ⟨164,-30⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨3,9⟩ ⟨128,2⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨208,-84⟩ ⟨-1,-1⟩ 3)))
private theorem c_60 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-458752) (753664) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-458752) (720896) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-458752) (720896) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,12⟩ ⟨192,-16⟩ ⟨0,-1⟩ 2) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨128,-16⟩ ⟨0,0⟩ 3))
private theorem c_63 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-458752) (688128) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,11⟩ ⟨212,32⟩ ⟨0,-3⟩ 3)) (.leaf ⟨4,11⟩ ⟨132,-16⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨7,14⟩ ⟨218,0⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3)))
private theorem c_64 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-458752) (753664) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-458752) (720896) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY3 (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_66 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-458752) (720896) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-458752) (720896) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_62 t_67
private theorem c_68 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-458752) (720896) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨11,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-327680) (720896) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-393216) (720896) (131072) (65536) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_51 t_70
private theorem c_71 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-393216) (655360) (131072) (131072) t_71 = true := combine_splitY3 (by decide) c_51 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-393216) (589824) (131072) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))))
private theorem c_73 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-458752) (720896) (65536) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨140,-44⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-76⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2)))
private theorem c_74 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-458752) (720896) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-458752) (720896) (65536) (65536) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨200,-56⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)))
private theorem c_76 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-458752) (720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-458752) (720896) (65536) (65536) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨140,-28⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 3))
private theorem c_78 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-327680) (720896) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-393216) (720896) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_72 t_79
private theorem c_80 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-393216) (655360) (131072) (131072) t_80 = true := combine_splitY3 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitY2 t_71 t_80
private theorem c_81 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-393216) (655360) (131072) (131072) t_81 = true := combine_splitY2 (by decide) c_71 c_80
private def t_82 : TwoVarTree := .splitX2 t_50 t_81
private theorem c_82 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-393216) (655360) (131072) (131072) t_82 = true := combine_splitX2 (by decide) c_50 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-393216) (589824) (131072) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-56⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-1,2⟩ ⟨212,44⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨212,72⟩ ⟨0,0⟩ 2))))
private theorem c_84 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨200,40⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,0⟩ 2))) (.leaf ⟨-1,1⟩ ⟨212,60⟩ ⟨0,0⟩ 4))
private theorem c_85 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-458752) (720896) (65536) (65536) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨200,-68⟩ ⟨0,0⟩ 7) (.leaf ⟨2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-13,-127⟩ ⟨0,0⟩ 7))
private theorem c_87 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-327680) (720896) (65536) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-393216) (720896) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-393216) (655360) (131072) (131072) t_89 = true := combine_splitY3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,2⟩ ⟨212,44⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_90 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-393216) (655360) (131072) (131072) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-393216) (655360) (131072) (131072) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))) .skip)
private theorem c_92 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-393216) (655360) (131072) (131072) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-393216) (655360) (131072) (131072) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_82 t_93
private theorem c_94 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-393216) (655360) (131072) (131072) t_94 = true := combine_splitY2 (by decide) c_82 c_93

def s3_tree_274 : TwoVarTree := t_94
theorem s3_cert_274 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-393216) (655360) (131072) (131072) s3_tree_274 = true := c_94

end DualSmale
