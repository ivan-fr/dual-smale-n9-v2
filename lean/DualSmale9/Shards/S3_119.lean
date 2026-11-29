import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_1 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (32768) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (98304) (868352) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_3 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (98304) (901120) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-13⟩ 2) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 1) (.splitY2 (.leafQ3 5) (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨3,-33⟩ ⟨150,2⟩ 4) (.leaf ⟨0,0⟩ ⟨3,-20⟩ ⟨80,-12⟩ 4)) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨218,64⟩ 4))))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-13⟩ 3) (.leafQ3 7)))
private theorem c_4 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (98304) (901120) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (98304) (901120) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (98304) (884736) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (65536) (884736) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-13⟩ 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip))))
private theorem c_8 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (65536) (884736) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (65536) (884736) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_10 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (32768) (868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨112,64⟩ ⟨0,0⟩ ⟨1,-15⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨17,-11⟩ ⟨218,84⟩ 8) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨83,146⟩ 3) (.leaf ⟨1,1⟩ ⟨11,-16⟩ ⟨204,-12⟩ 5))))
private theorem c_11 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (16384) (901120) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-7⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨16,-45⟩ ⟨128,8⟩ 6) (.leaf ⟨3,5⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨8,-29⟩ ⟨64,-10⟩ 3) (.leaf ⟨1,1⟩ ⟨7,-10⟩ ⟨152,-16⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (49152) (901120) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (32768) (901120) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-7⟩ 2) (.leafQ3 7)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-7⟩ 1) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨9,-9⟩ ⟨214,14⟩ 4))))
private theorem c_14 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (32768) (901120) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (32768) (901120) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (32768) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨23,-38⟩ ⟨64,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,16⟩ ⟨57,149⟩ 3) (.leaf ⟨1,2⟩ ⟨15,-19⟩ ⟨180,-8⟩ 8))) (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-20⟩ ⟨36,4⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨36,-67⟩ ⟨148,0⟩ 3) (.leaf ⟨0,0⟩ ⟨25,-56⟩ ⟨144,4⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (-753664) (737280) (32768) (16384) (32768) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨15,-26⟩ ⟨50,0⟩ 4) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨57,120⟩ 4))) .skip))
private theorem c_18 : checkTwoVarTree true (-753664) (770048) (32768) (16384) (32768) (884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (32768) (884736) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_20 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (32768) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-13⟩ 1) (.leaf ⟨0,0⟩ ⟨39,-50⟩ ⟨168,8⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨13,-15⟩ ⟨164,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨11,-15⟩ ⟨204,-18⟩ 4)) (.leaf ⟨1,2⟩ ⟨20,-24⟩ ⟨206,-4⟩ 5)))
private theorem c_21 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (16384) (901120) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨17,-14⟩ ⟨212,44⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨88,151⟩ 3) (.leaf ⟨1,2⟩ ⟨12,-16⟩ ⟨144,-10⟩ 4))) (.splitY2 (.leaf ⟨2,5⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨11,-20⟩ ⟨156,-26⟩ 3) (.leaf ⟨1,2⟩ ⟨11,-16⟩ ⟨176,-26⟩ 4))))
private theorem c_22 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (49152) (901120) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (32768) (901120) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (32768) (884736) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (32768) (884736) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY2 t_16 t_25
private theorem c_26 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (884736) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_16 c_25
private def t_27 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_27 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (868352) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-14⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨12,-8⟩ ⟨208,78⟩ 3) (.leaf ⟨1,1⟩ ⟨9,-8⟩ ⟨198,56⟩ 3)) (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨210,-18⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨26,-57⟩ ⟨140,8⟩ 4) (.leaf ⟨1,1⟩ ⟨13,-9⟩ ⟨218,72⟩ 4))))
private theorem c_28 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (81920) (901120) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-4,-13⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨7,-6⟩ ⟨188,52⟩ 4) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-60⟩ ⟨144,-12⟩ 4) (.leaf ⟨1,1⟩ ⟨8,-9⟩ ⟨210,42⟩ 4))))
private theorem c_29 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (114688) (901120) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (98304) (901120) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-14⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨9,-8⟩ ⟨218,46⟩ 4))) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨3,10⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨8,-5⟩ ⟨218,68⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨4,-5⟩ ⟨216,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨4,-5⟩ ⟨154,-2⟩ 3))))
private theorem c_31 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (98304) (901120) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (98304) (901120) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨53,117⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨59,134⟩ 3) (.leaf ⟨0,0⟩ ⟨15,-30⟩ ⟨82,6⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨49,118⟩ 3)))
private theorem c_33 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (81920) (901120) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨27,-84⟩ ⟨128,0⟩ 7) (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨11,32⟩ 4) (.leaf ⟨2,3⟩ ⟨6,-15⟩ ⟨212,-46⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨34,-83⟩ ⟨112,0⟩ 2) (.leaf ⟨1,2⟩ ⟨19,-26⟩ ⟨212,24⟩ 4))))
private theorem c_34 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (114688) (901120) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (98304) (901120) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨2,-5⟩ ⟨15,-1⟩ 5) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨53,97⟩ 3) (.leaf ⟨1,2⟩ ⟨11,-14⟩ ⟨152,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨9,-13⟩ ⟨212,-16⟩ 6) (.leaf ⟨1,2⟩ ⟨4,-7⟩ ⟨200,-42⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-54⟩ ⟨144,-40⟩ 4) (.leaf ⟨1,2⟩ ⟨10,-15⟩ ⟨204,-28⟩ 4))))
private theorem c_36 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (81920) (901120) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,3⟩ ⟨4,-7⟩ ⟨148,-14⟩ 3) (.leaf ⟨1,1⟩ ⟨11,-10⟩ ⟨212,56⟩ 3)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨25,-56⟩ ⟨140,0⟩ 4) (.leaf ⟨1,2⟩ ⟨9,-14⟩ ⟨204,-10⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨2,9⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨9,-7⟩ ⟨218,54⟩ 3)) (.leaf ⟨1,1⟩ ⟨13,-13⟩ ⟨212,38⟩ 6)))
private theorem c_37 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (114688) (901120) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (98304) (901120) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (98304) (901120) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (901120) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitY3 t_27 t_40
private theorem c_41 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (884736) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_27 c_40
private def t_42 : TwoVarTree := .splitX3 t_26 t_41
private theorem c_42 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (65536) (884736) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_26 c_41
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.leafQ3 4))))
private theorem c_43 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (32768) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_44 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (98304) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_45 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (98304) (901120) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leafQ3 7) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_46 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (98304) (901120) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (98304) (901120) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (98304) (884736) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (65536) (884736) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitX2 t_42 t_49
private theorem c_50 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (65536) (884736) (65536) (32768) t_50 = true := combine_splitX2 (by decide) c_42 c_49
private def t_51 : TwoVarTree := .splitY2 t_9 t_50
private theorem c_51 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (65536) (884736) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_9 c_50
private def t_52 : TwoVarTree := .splitY3 t_0 t_51
private theorem c_52 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (65536) (851968) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_0 c_51
private def t_53 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_53 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (196608) (819200) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_54 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (163840) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-27⟩ 6) (.leafQ3 7)) (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_55 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (163840) (901120) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 4) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_56 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (147456) (901120) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨202,68⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨212,12⟩ 6) (.leafQ3 4)))
private theorem c_57 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (180224) (901120) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (163840) (901120) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 4))
private theorem c_59 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (163840) (901120) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (163840) (901120) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (163840) (901120) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (163840) (884736) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-4,-27⟩ 7) (.splitY3 (.leaf ⟨5,99⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨1,33⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-54⟩ 2) (.splitY3 (.leaf ⟨6,99⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨1,22⟩ ⟨0,0⟩ ⟨48,0⟩ 3))))
private theorem c_63 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (229376) (868352) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,-53⟩ 5) (.splitY3 (.leaf ⟨3,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨2,51⟩ ⟨0,0⟩ ⟨136,0⟩ 7))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-53⟩ 2) (.splitY3 (.leaf ⟨2,33⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨3,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_64 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (229376) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (229376) (868352) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨-1,-4⟩ ⟨218,12⟩ 6) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leaf ⟨2,9⟩ ⟨0,-1⟩ ⟨128,-36⟩ 4) (.leafQ3 4))))
private theorem c_66 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (229376) (901120) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.leafQ3 4) (.leafQ3 7)))
private theorem c_67 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (229376) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (229376) (901120) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (229376) (884736) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_62 t_69
private theorem c_70 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (196608) (884736) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_62 c_69
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip)))
private theorem c_71 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (163840) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 5)) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,-4⟩ ⟨218,40⟩ 3) .skip)) .skip)))
private theorem c_72 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (229376) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (196608) (884736) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (196608) (884736) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_75 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,-2⟩ ⟨51,168⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨16,-36⟩ ⟨160,30⟩ 3) (.leaf ⟨1,2⟩ ⟨6,-7⟩ ⟨218,38⟩ 3))))
private theorem c_76 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (147456) (892928) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,4⟩ ⟨2,-3⟩ ⟨202,32⟩ 3) (.leaf ⟨0,7⟩ ⟨1,-3⟩ ⟨214,8⟩ 5)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨5,-60⟩ ⟨152,-26⟩ 7) (.leaf ⟨0,2⟩ ⟨8,-19⟩ ⟨162,30⟩ 6)))
private theorem c_77 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (147456) (909312) (16384) (8192) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (147456) (901120) (16384) (16384) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨154,10⟩ 6) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨9,-39⟩ ⟨128,24⟩ 3) (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨112,-24⟩ 3)) (.leaf ⟨1,2⟩ ⟨3,-3⟩ ⟨218,44⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨5,-6⟩ ⟨218,24⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨192,-24⟩ 5))))
private theorem c_79 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (180224) (901120) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (163840) (901120) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leafQ3 3))) (.leafQ3 6)) (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-3⟩ ⟨212,-10⟩ 8) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨160,-24⟩ 4)))
private theorem c_81 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (163840) (901120) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (163840) (901120) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨56,165⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨58,161⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨47,178⟩ 4) (.leaf ⟨0,1⟩ ⟨17,-35⟩ ⟨162,38⟩ 7))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨44,131⟩ 3) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨12,35⟩ 4))))
private theorem c_83 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (147456) (901120) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨19,-73⟩ ⟨144,0⟩ 3) (.leaf ⟨0,2⟩ ⟨7,-24⟩ ⟨86,4⟩ 4)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨20,-41⟩ ⟨218,16⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨17,-60⟩ ⟨138,0⟩ 4) (.leaf ⟨1,2⟩ ⟨8,-7⟩ ⟨218,72⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨21,-59⟩ ⟨148,12⟩ 4))))
private theorem c_84 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (180224) (901120) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (163840) (901120) (32768) (16384) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨8,-9⟩ ⟨212,30⟩ 2) (.leaf ⟨0,1⟩ ⟨3,-10⟩ ⟨73,3⟩ 4)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨71,171⟩ 5) (.leaf ⟨3,6⟩ ⟨5,-14⟩ ⟨200,-66⟩ 4)))
private theorem c_86 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (147456) (892928) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨2,5⟩ ⟨2,-6⟩ ⟨152,-42⟩ 5) (.leaf ⟨0,1⟩ ⟨11,-9⟩ ⟨174,90⟩ 6)) (.splitX2 (.leaf ⟨3,5⟩ ⟨4,-17⟩ ⟨200,-82⟩ 4) (.leaf ⟨1,1⟩ ⟨7,-10⟩ ⟨212,6⟩ 4)))
private theorem c_87 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (147456) (909312) (16384) (8192) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (147456) (901120) (16384) (16384) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨172,-24⟩ 6) (.leafQ3 3)) (.leaf ⟨1,2⟩ ⟨7,-8⟩ ⟨154,18⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨3,-3⟩ ⟨98,12⟩ 4) (.leaf ⟨2,3⟩ ⟨3,-6⟩ ⟨212,-42⟩ 2)) (.leaf ⟨1,3⟩ ⟨7,-9⟩ ⟨212,-4⟩ 4)))
private theorem c_89 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (180224) (901120) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (163840) (901120) (32768) (16384) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_85 t_90
private theorem c_91 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (163840) (901120) (32768) (16384) t_91 = true := combine_splitX2 (by decide) c_85 c_90
private def t_92 : TwoVarTree := .splitY2 t_82 t_91
private theorem c_92 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (901120) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_82 c_91
private def t_93 : TwoVarTree := .splitY3 t_75 t_92
private theorem c_93 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (884736) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_75 c_92
private def t_94 : TwoVarTree := (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,-13⟩ 6)
private theorem c_94 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (212992) (868352) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨200,16⟩ 3)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨4,-31⟩ ⟨66,4⟩ 4) (.leaf ⟨1,2⟩ ⟨3,-6⟩ ⟨212,32⟩ 7)))
private theorem c_95 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (245760) (860160) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨-2,-21⟩ ⟨146,-4⟩ 3) (.leafQ3 3)) (.leaf ⟨0,1⟩ ⟨4,-7⟩ ⟨112,76⟩ 6)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-4,-41⟩ 4))
private theorem c_96 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (245760) (876544) (16384) (8192) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (245760) (868352) (16384) (16384) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (229376) (868352) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-52⟩ 3) (.splitY3 (.leaf ⟨3,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 7)))
private theorem c_99 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (229376) (868352) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (229376) (868352) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨26,125⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,-51⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨12,-87⟩ ⟨128,0⟩ 7)))
private theorem c_101 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (212992) (868352) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨4,-37⟩ ⟨64,-4⟩ 3) (.leaf ⟨0,4⟩ ⟨7,-19⟩ ⟨186,16⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨25,162⟩ 4) (.splitX3 (.leaf ⟨-2,0⟩ ⟨54,14⟩ ⟨-21,210⟩ 2) (.leaf ⟨-1,8⟩ ⟨1,-2⟩ ⟨208,-8⟩ 4)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨22,-87⟩ ⟨160,0⟩ 3) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨5,33⟩ 4))))
private theorem c_102 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (245760) (868352) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (229376) (868352) (32768) (16384) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-51⟩ 5)
private theorem c_104 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (212992) (868352) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨3,-4⟩ ⟨216,72⟩ 6) (.leaf ⟨2,14⟩ ⟨1,-3⟩ ⟨208,-48⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨17,-60⟩ ⟨146,16⟩ 5) (.splitX3 (.leaf ⟨-1,10⟩ ⟨3,-5⟩ ⟨212,-8⟩ 5) (.leaf ⟨1,4⟩ ⟨1,-4⟩ ⟨212,-36⟩ 3))))
private theorem c_105 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (245760) (860160) (16384) (8192) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨6,-19⟩ ⟨66,14⟩ 3) (.leaf ⟨-1,13⟩ ⟨1,-1⟩ ⟨152,-4⟩ 2)) (.leaf ⟨1,3⟩ ⟨1,-4⟩ ⟨212,-48⟩ 5)) (.leaf ⟨2,3⟩ ⟨4,-9⟩ ⟨212,-20⟩ 3))
private theorem c_106 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (245760) (876544) (16384) (8192) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (245760) (868352) (16384) (16384) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_104 t_107
private theorem c_108 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (229376) (868352) (32768) (16384) t_108 = true := combine_splitX3 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .splitX2 t_103 t_108
private theorem c_109 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (229376) (868352) (32768) (16384) t_109 = true := combine_splitX2 (by decide) c_103 c_108
private def t_110 : TwoVarTree := .splitY2 t_100 t_109
private theorem c_110 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (868352) (32768) (16384) t_110 = true := combine_splitY2 (by decide) c_100 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,11⟩ ⟨0,-1⟩ ⟨128,-48⟩ 4) (.leaf ⟨4,9⟩ ⟨0,-1⟩ ⟨118,-60⟩ 4)) (.leafQ3 3)) (.leaf ⟨4,7⟩ ⟨0,-3⟩ ⟨212,-90⟩ 4))
private theorem c_111 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (212992) (892928) (16384) (8192) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨3,12⟩ ⟨0,-1⟩ ⟨148,-44⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨140,-40⟩ 3) (.leaf ⟨3,11⟩ ⟨1,-1⟩ ⟨176,-32⟩ 2)) (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨112,64⟩ 5)))
private theorem c_112 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (212992) (909312) (16384) (8192) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (212992) (901120) (16384) (16384) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.splitX3 (.leaf ⟨3,5⟩ ⟨-1,-3⟩ ⟨212,-90⟩ 2) (.leaf ⟨0,0⟩ ⟨6,-39⟩ ⟨124,6⟩ 3)) (.leaf ⟨0,1⟩ ⟨5,-6⟩ ⟨120,56⟩ 7))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨5,-7⟩ ⟨132,80⟩ 5))))
private theorem c_114 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (245760) (901120) (16384) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (229376) (901120) (32768) (16384) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 7))
private theorem c_116 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (229376) (901120) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (229376) (901120) (32768) (16384) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨6,-61⟩ ⟨136,-16⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨5,-8⟩ ⟨212,20⟩ 2) (.leaf ⟨2,4⟩ ⟨0,-3⟩ ⟨212,-58⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨8,-63⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨144,-48⟩ 5))) (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨37,184⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨13,-62⟩ ⟨128,0⟩ 5))))
private theorem c_118 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (212992) (901120) (16384) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-31⟩ ⟨76,2⟩ 5) (.splitX3 (.leaf ⟨-1,6⟩ ⟨2,-3⟩ ⟨154,8⟩ 3) (.leaf ⟨0,4⟩ ⟨1,-3⟩ ⟨182,-24⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨2,-61⟩ ⟨152,-20⟩ 6))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,3⟩ ⟨0,-4⟩ ⟨208,-90⟩ 2) (.leaf ⟨-2,11⟩ ⟨1,-1⟩ ⟨192,-2⟩ 6)) (.leafQ3 4)) (.leaf ⟨3,3⟩ ⟨2,-11⟩ ⟨212,-84⟩ 3)))
private theorem c_119 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (245760) (901120) (16384) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (229376) (901120) (32768) (16384) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 3)) (.leaf ⟨2,3⟩ ⟨5,-9⟩ ⟨212,-14⟩ 3)) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨168,-34⟩ 6)) (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨2,2⟩ ⟨2,-7⟩ ⟨214,-58⟩ 3)) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨154,-10⟩ 4))))
private theorem c_121 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (229376) (901120) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (229376) (901120) (32768) (16384) t_122 = true := combine_splitX2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY2 t_117 t_122
private theorem c_123 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (901120) (32768) (16384) t_123 = true := combine_splitY2 (by decide) c_117 c_122
private def t_124 : TwoVarTree := .splitY3 t_110 t_123
private theorem c_124 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (884736) (32768) (32768) t_124 = true := combine_splitY3 (by decide) c_110 c_123
private def t_125 : TwoVarTree := .splitX3 t_93 t_124
private theorem c_125 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (196608) (884736) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_93 c_124
private def t_126 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leafQ3 4) (.leafQ3 4))))
private theorem c_126 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (163840) (868352) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_127 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (163840) (901120) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_128 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (163840) (901120) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (163840) (901120) (32768) (16384) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY3 t_126 t_129
private theorem c_130 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (163840) (884736) (32768) (32768) t_130 = true := combine_splitY3 (by decide) c_126 c_129
private def t_131 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨4,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,3⟩ ⟨0,-3⟩ ⟨212,-54⟩ 6))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨3,25⟩ ⟨1,-2⟩ ⟨176,-16⟩ 6) (.leafQ3 3))))
private theorem c_131 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (229376) (868352) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨76,-22⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,-128⟩ 5) (.leafQ3 5))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_132 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (229376) (868352) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (229376) (868352) (32768) (16384) t_133 = true := combine_splitY2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_134 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (229376) (901120) (32768) (16384) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_135 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (229376) (901120) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitY2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (229376) (901120) (32768) (16384) t_136 = true := combine_splitY2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitY3 t_133 t_136
private theorem c_137 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (229376) (884736) (32768) (32768) t_137 = true := combine_splitY3 (by decide) c_133 c_136
private def t_138 : TwoVarTree := .splitX3 t_130 t_137
private theorem c_138 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (196608) (884736) (65536) (32768) t_138 = true := combine_splitX3 (by decide) c_130 c_137
private def t_139 : TwoVarTree := .splitX2 t_125 t_138
private theorem c_139 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (196608) (884736) (65536) (32768) t_139 = true := combine_splitX2 (by decide) c_125 c_138
private def t_140 : TwoVarTree := .splitY2 t_74 t_139
private theorem c_140 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (196608) (884736) (65536) (32768) t_140 = true := combine_splitY2 (by decide) c_74 c_139
private def t_141 : TwoVarTree := .splitY3 t_53 t_140
private theorem c_141 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (196608) (851968) (65536) (65536) t_141 = true := combine_splitY3 (by decide) c_53 c_140
private def t_142 : TwoVarTree := .splitX3 t_52 t_141
private theorem c_142 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (131072) (851968) (131072) (65536) t_142 = true := combine_splitX3 (by decide) c_52 c_141

def s3_tree_119 : TwoVarTree := t_142
theorem s3_cert_119 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (131072) (851968) (131072) (65536) s3_tree_119 = true := c_142

end DualSmale
