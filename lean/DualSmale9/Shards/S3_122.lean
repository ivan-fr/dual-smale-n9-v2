import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 6)) (.leafQ3 4))
private theorem c_0 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (32768) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-6⟩ ⟨218,72⟩ 7) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨3,-4⟩ ⟨154,-10⟩ 7) (.splitX2 (.leaf ⟨3,5⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨146,-18⟩ 4))) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨218,34⟩ 5))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (32768) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (32768) (933888) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_3 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (32768) (966656) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (32768) (950272) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (98304) (933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨154,2⟩ 4)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨206,-28⟩ 8) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨218,60⟩ 5)) (.leafQ3 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_6 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (98304) (933888) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (98304) (933888) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (98304) (966656) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (98304) (950272) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (65536) (950272) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip)) .skip))
private theorem c_11 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (65536) (950272) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (65536) (950272) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨15,-11⟩ ⟨218,62⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-8⟩ ⟨154,-30⟩ 4)) (.leaf ⟨1,1⟩ ⟨19,-14⟩ ⟨218,62⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨10,-9⟩ ⟨218,22⟩ 4) (.leaf ⟨1,1⟩ ⟨10,-13⟩ ⟨204,-16⟩ 6)))
private theorem c_13 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (16384) (933888) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨218,-2⟩ 4)) (.leaf ⟨2,5⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.splitY2 (.leaf ⟨1,1⟩ ⟨5,-8⟩ ⟨218,-6⟩ 6) (.leaf ⟨1,1⟩ ⟨7,-11⟩ ⟨196,-22⟩ 8)))
private theorem c_14 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (49152) (933888) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (32768) (933888) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 6))
private theorem c_16 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (32768) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (32768) (933888) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨48,2⟩ ⟨47,87⟩ 3) (.leaf ⟨1,1⟩ ⟨15,-20⟩ ⟨212,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨34,-71⟩ ⟨158,-16⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨20,-17⟩ ⟨212,36⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨91,166⟩ 4)))
private theorem c_18 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (16384) (933888) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨76,147⟩ 3) (.leaf ⟨1,1⟩ ⟨9,-14⟩ ⟨164,-20⟩ 4)) (.leaf ⟨0,0⟩ ⟨40,-67⟩ ⟨154,12⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨9,-16⟩ ⟨188,-22⟩ 6) (.leaf ⟨0,0⟩ ⟨25,-56⟩ ⟨144,0⟩ 6)))
private theorem c_19 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (49152) (933888) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (32768) (933888) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leafQ3 4)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨5,-10⟩ ⟨140,-38⟩ 4) (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.leaf ⟨1,1⟩ ⟨11,-14⟩ ⟨212,-2⟩ 4)))
private theorem c_21 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (32768) (933888) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (32768) (933888) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (933888) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨11,-11⟩ ⟨218,28⟩ 4) (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨1,1⟩ ⟨4,-7⟩ ⟨154,-26⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨216,-42⟩ 6))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_24 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (32768) (966656) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨21,-21⟩ ⟨218,32⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨16,-17⟩ ⟨218,20⟩ 5) (.leaf ⟨1,1⟩ ⟨9,-15⟩ ⟨204,-40⟩ 8))) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_25 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (32768) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (966656) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (950272) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨218,-18⟩ 5) (.leaf ⟨2,5⟩ ⟨2,-4⟩ ⟨178,-32⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-43⟩ ⟨116,-12⟩ 5) (.leaf ⟨1,2⟩ ⟨6,-8⟩ ⟨204,-20⟩ 6))) (.leaf ⟨1,1⟩ ⟨9,-9⟩ ⟨218,50⟩ 7))
private theorem c_28 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (81920) (933888) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,9⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 3)) (.splitX2 (.leaf ⟨2,3⟩ ⟨3,-8⟩ ⟨212,-42⟩ 4) (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨212,-42⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨154,-34⟩ 4) (.leaf ⟨2,3⟩ ⟨2,-6⟩ ⟨170,-58⟩ 4)))
private theorem c_29 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (114688) (933888) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (98304) (933888) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.leafQ3 6) (.leafQ3 6))
private theorem c_31 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (98304) (933888) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (98304) (933888) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-14⟩ ⟨34,2⟩ 3) (.leaf ⟨1,2⟩ ⟨9,-14⟩ ⟨210,-16⟩ 6)) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨61,152⟩ 6)) (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨5,-17⟩ ⟨212,-50⟩ 5) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨9,-17⟩ ⟨204,-24⟩ 7))) (.leaf ⟨1,1⟩ ⟨7,-10⟩ ⟨154,-14⟩ 7)))
private theorem c_33 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (98304) (933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leafQ3 3) (.leaf ⟨1,2⟩ ⟨9,-13⟩ ⟨204,-28⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨5,-8⟩ ⟨150,-22⟩ 5) (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨128,0⟩ 7)))
private theorem c_34 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (98304) (933888) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (98304) (933888) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (933888) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨210,-24⟩ 5) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨208,-42⟩ 7)) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨200,-44⟩ 5))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_37 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (98304) (966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,5⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitY2 (.leaf ⟨0,1⟩ ⟨8,-5⟩ ⟨152,84⟩ 8) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))) (.splitX3 (.leafQ3 5) (.leafQ3 5)))
private theorem c_38 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (98304) (966656) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (966656) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (950272) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX3 t_27 t_40
private theorem c_41 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (65536) (950272) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_27 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_42 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (32768) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) (.leafQ3 2))))
private theorem c_43 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (98304) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (65536) (950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (65536) (950272) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY2 t_12 t_45
private theorem c_46 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (65536) (950272) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_12 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))) .skip)
private theorem c_47 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (65536) (1015808) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-18⟩ ⟨204,-44⟩ 4) (.leaf ⟨1,1⟩ ⟨10,-16⟩ ⟨218,-30⟩ 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨214,-38⟩ 5) (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨218,-24⟩ 3))) (.leafQ3 6)))
private theorem c_48 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (999424) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_49 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (1032192) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (32768) (1015808) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3))
private theorem c_51 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (98304) (999424) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨10,-8⟩ ⟨160,68⟩ 7)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨7,-6⟩ ⟨172,82⟩ 6) (.leafQ3 7)) (.leafQ3 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (98304) (999424) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (999424) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_54 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (1032192) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (98304) (1015808) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_50 t_55
private theorem c_56 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (65536) (1015808) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_50 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.leafQ3 5)))
private theorem c_57 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (65536) (1015808) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (65536) (1015808) (65536) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_47 t_58
private theorem c_59 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (65536) (1015808) (65536) (32768) t_59 = true := combine_splitY2 (by decide) c_47 c_58
private def t_60 : TwoVarTree := .splitY3 t_46 t_59
private theorem c_60 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (65536) (983040) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_46 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) .skip))
private theorem c_61 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (163840) (933888) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_62 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (163840) (933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (163840) (933888) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_64 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (163840) (966656) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (163840) (950272) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_66 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (229376) (933888) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_67 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (229376) (966656) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (229376) (950272) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (196608) (950272) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip) .skip)
private theorem c_70 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (196608) (950272) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (196608) (950272) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨3,7⟩ ⟨2,-6⟩ ⟨212,-74⟩ 5) (.leaf ⟨0,0⟩ ⟨14,-37⟩ ⟨120,16⟩ 3)) (.leafQ3 4)))
private theorem c_72 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (147456) (925696) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.leafQ3 4) (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-4⟩ ⟨212,-34⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨120,0⟩ 4)) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (147456) (942080) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (147456) (933888) (16384) (16384) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨11,-38⟩ ⟨122,14⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨204,-44⟩ 3)) (.leaf ⟨0,1⟩ ⟨3,-3⟩ ⟨116,44⟩ 5))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 4) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (180224) (933888) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (163840) (933888) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 4))
private theorem c_77 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (163840) (933888) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (163840) (933888) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨3,5⟩ ⟨3,-13⟩ ⟨198,-74⟩ 5) (.leaf ⟨2,3⟩ ⟨12,-20⟩ ⟨218,-12⟩ 3)) (.leaf ⟨2,3⟩ ⟨9,-16⟩ ⟨218,-18⟩ 3))
private theorem c_79 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (147456) (933888) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨2,-61⟩ ⟨156,-26⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨64,16⟩ 3) (.leaf ⟨0,5⟩ ⟨1,-1⟩ ⟨142,-12⟩ 5))) (.splitX2 .skip (.splitX3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨124,0⟩ 4) (.leaf ⟨0,1⟩ ⟨12,-21⟩ ⟨150,48⟩ 3))))
private theorem c_80 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (180224) (925696) (16384) (8192) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨154,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨1,-2⟩ ⟨152,-14⟩ 5)) (.leaf ⟨0,1⟩ ⟨4,-3⟩ ⟨126,48⟩ 5)) (.splitX2 .skip (.splitX3 (.leaf ⟨0,4⟩ ⟨3,-5⟩ ⟨212,-8⟩ 4) (.leaf ⟨0,3⟩ ⟨1,-4⟩ ⟨150,-16⟩ 5))))
private theorem c_81 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (180224) (942080) (16384) (8192) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (180224) (933888) (16384) (16384) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX3 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (163840) (933888) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨4,-6⟩ ⟨152,-32⟩ 6) (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨150,-42⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨3,-6⟩ ⟨218,-42⟩ 3) (.splitX2 (.leaf ⟨0,2⟩ ⟨13,-31⟩ ⟨150,18⟩ 3) (.leaf ⟨0,1⟩ ⟨10,-9⟩ ⟨178,82⟩ 5))) (.leafQ3 5)))
private theorem c_84 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (163840) (933888) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (163840) (933888) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_78 t_85
private theorem c_86 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (933888) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_78 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨152,-58⟩ 7) (.leaf ⟨1,4⟩ ⟨1,-1⟩ ⟨148,-16⟩ 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_87 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (163840) (966656) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,4⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨0,3⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨0,0⟩ ⟨32,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨0,0⟩ ⟨32,0⟩ 7))) (.splitX3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_88 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (163840) (966656) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (966656) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY3 t_86 t_89
private theorem c_90 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (950272) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_86 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,11⟩ ⟨0,-1⟩ ⟨172,-36⟩ 3) (.splitX2 (.leafQ3 4) (.leaf ⟨1,5⟩ ⟨1,-1⟩ ⟨106,-32⟩ 6))) (.leafQ3 6)) (.splitY3 (.leafQ3 7) (.leafQ3 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_91 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (229376) (933888) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨5,-6⟩ ⟨218,40⟩ 6) (.splitY2 (.leaf ⟨1,10⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨0,5⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitY3 (.leaf ⟨3,3⟩ ⟨1,-7⟩ ⟨212,-90⟩ 3) (.leaf ⟨2,3⟩ ⟨1,-4⟩ ⟨218,-58⟩ 3)))
private theorem c_92 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (229376) (933888) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨168,-40⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨148,-42⟩ 4)) (.leafQ3 4)) (.splitY3 (.leaf ⟨2,3⟩ ⟨2,-5⟩ ⟨212,-58⟩ 3) (.leafQ3 3)))
private theorem c_93 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (229376) (933888) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (229376) (933888) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_91 t_94
private theorem c_95 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (933888) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 5))
private theorem c_96 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (229376) (966656) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,5⟩ ⟨0,0⟩ ⟨66,0⟩ 8) (.splitY2 (.leafQ3 3) (.leaf ⟨0,3⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-3⟩ ⟨170,-54⟩ 4) (.leaf ⟨0,2⟩ ⟨2,-3⟩ ⟨186,8⟩ 5))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_97 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (229376) (966656) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (966656) (32768) (16384) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY3 t_95 t_98
private theorem c_99 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (950272) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitX3 t_90 t_99
private theorem c_100 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (196608) (950272) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_90 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 7) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_101 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (163840) (950272) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_102 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (229376) (950272) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (196608) (950272) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (196608) (950272) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitY2 t_71 t_104
private theorem c_105 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (196608) (950272) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_71 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip)) .skip)
private theorem c_106 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (196608) (1015808) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))
private theorem c_107 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (163840) (999424) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨3,-8⟩ ⟨212,-58⟩ 5) (.leafQ3 4)) (.splitY3 (.leafQ3 7) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_108 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (163840) (999424) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (999424) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_110 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (1032192) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (163840) (1015808) (32768) (32768) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 2)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨2,-5⟩ ⟨162,-6⟩ 6) (.leaf ⟨0,1⟩ ⟨3,-3⟩ ⟨168,36⟩ 8)) (.leafQ3 5)) (.leafQ3 5)))
private theorem c_112 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (999424) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨0,1⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.leafQ3 3)))
private theorem c_113 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (1032192) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (229376) (1015808) (32768) (32768) t_114 = true := combine_splitY3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_111 t_114
private theorem c_115 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (196608) (1015808) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))
private theorem c_116 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (196608) (1015808) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (196608) (1015808) (65536) (32768) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_106 t_117
private theorem c_118 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (196608) (1015808) (65536) (32768) t_118 = true := combine_splitY2 (by decide) c_106 c_117
private def t_119 : TwoVarTree := .splitY3 t_105 t_118
private theorem c_119 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (196608) (983040) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_105 c_118
private def t_120 : TwoVarTree := .splitX3 t_60 t_119
private theorem c_120 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (131072) (983040) (131072) (65536) t_120 = true := combine_splitX3 (by decide) c_60 c_119

def s3_tree_122 : TwoVarTree := t_120
theorem s3_cert_122 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (131072) (983040) (131072) (65536) s3_tree_122 = true := c_120

end DualSmale
