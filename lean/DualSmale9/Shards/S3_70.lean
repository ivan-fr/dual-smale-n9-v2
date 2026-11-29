import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_0 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨13,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨28,0⟩ ⟨3,-3⟩ 3)))) (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2))))
private theorem c_1 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-884736) (360448) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_2 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-819200) (360448) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-851968) (360448) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨15,-16⟩ 2) (.leaf ⟨1,0⟩ ⟨190,0⟩ ⟨17,-16⟩ 3)) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨202,-22⟩ ⟨17,-21⟩ 3) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨19,-17⟩ 4)) (.leaf ⟨0,0⟩ ⟨106,4⟩ ⟨9,-9⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-884736) (360448) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨132,4⟩ ⟨17,-17⟩ 7) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨17,-22⟩ 3)) (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) .skip)) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_5 : checkTwoVarTree true (-475136) (827392) (16384) (8192) (-884736) (360448) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨14,-18⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨15,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨186,-4⟩ ⟨15,-17⟩ 3))) (.leaf ⟨0,0⟩ ⟨98,4⟩ ⟨9,-9⟩ 3)))
private theorem c_6 : checkTwoVarTree true (-475136) (843776) (16384) (8192) (-884736) (360448) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-884736) (360448) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-884736) (360448) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_9 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-819200) (360448) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-851968) (360448) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_3 t_10
private theorem c_11 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-851968) (360448) (65536) (32768) t_11 = true := combine_splitY2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨134,2⟩ ⟨14,-18⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨15,-21⟩ 5)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨156,18⟩ ⟨17,-18⟩ 3) .skip)))) .skip)) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_12 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-851968) (360448) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (360448) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_0 t_13
private theorem c_14 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (327680) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_15 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨74,-40⟩ ⟨2,-7⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_16 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (360448) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (327680) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_18 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (327680) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_20 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨12,-21⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨12,-15⟩ 5) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨12,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨11,-14⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_21 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨144,24⟩ ⟨16,-15⟩ 5) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨11,-13⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,16⟩ ⟨13,-16⟩ 5))) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_22 : checkTwoVarTree true (-409600) (860160) (16384) (8192) (-884736) (360448) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨12,-14⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨10,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨10,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨7,-13⟩ 3)))
private theorem c_23 : checkTwoVarTree true (-409600) (876544) (16384) (8192) (-884736) (360448) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-884736) (360448) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_26 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-819200) (360448) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (360448) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (327680) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_29 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (294912) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_30 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (360448) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (327680) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitX2 t_19 t_32
private theorem c_33 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-851968) (327680) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_19 c_32
private def t_34 : TwoVarTree := .splitY2 t_14 t_33
private theorem c_34 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_34 = true := combine_splitY2 (by decide) c_14 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_35 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (294912) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY3 (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) .skip))
private theorem c_36 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-884736) (360448) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨164,36⟩ ⟨17,-17⟩ 5) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-15⟩ 4)) (.splitY2 .skip (.leaf ⟨0,-1⟩ ⟨218,-56⟩ ⟨14,-35⟩ 3))) (.leaf ⟨1,0⟩ ⟨212,-4⟩ ⟨10,-10⟩ 5))))
private theorem c_37 : checkTwoVarTree true (-376832) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY3 (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,32⟩ ⟨13,-20⟩ 6)) .skip) (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨0,1⟩ 2))))
private theorem c_38 : checkTwoVarTree true (-344064) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-884736) (360448) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨204,28⟩ ⟨13,-12⟩ 7) (.leaf ⟨1,0⟩ ⟨218,-72⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨10,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨10,-14⟩ 5)) (.leaf ⟨1,0⟩ ⟨218,-56⟩ ⟨7,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_40 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-884736) (360448) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨144,14⟩ ⟨10,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨156,16⟩ ⟨10,-11⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨148,32⟩ ⟨11,-21⟩ 5) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨7,-13⟩ 4))) (.leaf ⟨1,0⟩ ⟨156,-32⟩ ⟨0,0⟩ 6)))
private theorem c_41 : checkTwoVarTree true (-344064) (892928) (16384) (8192) (-884736) (360448) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨9,-13⟩ 4)) (.leaf ⟨1,0⟩ ⟨206,-72⟩ ⟨0,0⟩ 3)))
private theorem c_42 : checkTwoVarTree true (-344064) (909312) (16384) (8192) (-884736) (360448) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-884736) (360448) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-884736) (360448) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-884736) (360448) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨62,1⟩ ⟨0,0⟩ ⟨0,1⟩ 8) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_46 : checkTwoVarTree true (-294912) (868352) (32768) (16384) (-884736) (360448) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨166,32⟩ ⟨10,-23⟩ 8)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_47 : checkTwoVarTree true (-311296) (892928) (16384) (8192) (-884736) (360448) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨196,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨5,-14⟩ 6) (.leaf ⟨1,0⟩ ⟨152,16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨186,-32⟩ ⟨0,0⟩ 3)))
private theorem c_48 : checkTwoVarTree true (-311296) (909312) (16384) (8192) (-884736) (360448) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-311296) (901120) (16384) (16384) (-884736) (360448) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_50 : checkTwoVarTree true (-278528) (892928) (16384) (8192) (-884736) (360448) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.leaf ⟨1,0⟩ ⟨178,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨5,-11⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨7,-11⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,2⟩ ⟨6,-9⟩ 4))) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨0,0⟩ 6)))
private theorem c_51 : checkTwoVarTree true (-278528) (909312) (16384) (8192) (-884736) (360448) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-278528) (901120) (16384) (16384) (-884736) (360448) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-294912) (901120) (32768) (16384) (-884736) (360448) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitY2 t_46 t_53
private theorem c_54 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-884736) (360448) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_46 c_53
private def t_55 : TwoVarTree := .splitX2 t_45 t_54
private theorem c_55 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-884736) (360448) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_45 c_54
private def t_56 : TwoVarTree := .splitY2 t_36 t_55
private theorem c_56 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-884736) (360448) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_36 c_55
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_57 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-819200) (360448) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (360448) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_35 t_58
private theorem c_59 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_35 c_58
private def t_60 : TwoVarTree := .splitX2 t_34 t_59
private theorem c_60 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) t_60 = true := combine_splitX2 (by decide) c_34 c_59

def s3_tree_70 : TwoVarTree := t_60
theorem s3_cert_70 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) s3_tree_70 = true := c_60

end DualSmale
