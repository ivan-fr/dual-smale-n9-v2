import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,12⟩ ⟨204,-24⟩ ⟨0,-1⟩ 4)))) .skip) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨150,-18⟩ ⟨0,-3⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨4,12⟩ ⟨208,-12⟩ ⟨0,-1⟩ 5) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,9⟩ ⟨154,16⟩ ⟨0,-2⟩ 2) (.leaf ⟨1,3⟩ ⟨56,8⟩ ⟨0,0⟩ 5)) .skip))))))) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-458752) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨216,26⟩ ⟨1,-2⟩ 6))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨212,72⟩ ⟨0,-4⟩ 3))) (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨5,5⟩ ⟨214,-4⟩ ⟨1,-3⟩ 2)) .skip) (.leaf ⟨2,8⟩ ⟨214,72⟩ ⟨1,-2⟩ 4)))) .skip)))) .skip)
private theorem c_1 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-458752) (983040) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨192,0⟩ ⟨1,-3⟩ 6)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨7,9⟩ ⟨218,-8⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,4⟩ ⟨200,56⟩ ⟨1,-3⟩ 5))))) .skip)) .skip)
private theorem c_2 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-458752) (983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨1,6⟩ ⟨144,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,6⟩ ⟨200,16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨7,9⟩ ⟨180,-24⟩ ⟨0,-3⟩ 3)) .skip) (.leaf ⟨3,8⟩ ⟨188,-8⟩ ⟨0,-1⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨96,16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨152,12⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,7⟩ ⟨168,40⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_3 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-458752) (983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨218,0⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨68,8⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,3⟩ ⟨72,32⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨2,9⟩ ⟨200,34⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,4⟩ ⟨200,32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_4 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-458752) (983040) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-458752) (983040) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-458752) (983040) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨3,6⟩ ⟨146,-2⟩ ⟨0,-2⟩ 3) (.leaf ⟨3,6⟩ ⟨204,8⟩ ⟨0,-2⟩ 2))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨5,8⟩ ⟨218,0⟩ ⟨1,-2⟩ 3)) .skip) (.splitY3 (.leaf ⟨5,6⟩ ⟨218,-32⟩ ⟨1,-2⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨184,40⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,6⟩ ⟨196,0⟩ ⟨0,-2⟩ 3)) (.leaf ⟨3,6⟩ ⟨200,16⟩ ⟨0,-1⟩ 2)))) .skip)
private theorem c_7 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-458752) (983040) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨218,28⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,3⟩ ⟨148,28⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨148,-8⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨214,28⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨148,32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨96,20⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_8 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-458752) (983040) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-458752) (983040) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨160,40⟩ ⟨0,0⟩ 4) (.leaf ⟨5,7⟩ ⟨212,-24⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,4⟩ ⟨160,60⟩ ⟨0,0⟩ 4) (.leaf ⟨5,7⟩ ⟨204,-8⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨218,-8⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨4,5⟩ ⟨202,8⟩ ⟨0,0⟩ 2) .skip)) .skip))
private theorem c_10 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-458752) (983040) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-458752) (983040) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-458752) (983040) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitX2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-458752) (983040) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitY2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-458752) (983040) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-327680) (983040) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨57,-10⟩ ⟨0,0⟩ 3)))))) .skip))
private theorem c_16 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-360448) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,16⟩ ⟨214,36⟩ ⟨1,-2⟩ 3))))) .skip)
private theorem c_17 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-360448) (950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨160,0⟩ ⟨0,-2⟩ 2)))) (.splitY2 (.splitX3 (.leaf ⟨3,6⟩ ⟨71,0⟩ ⟨0,-1⟩ 4) (.splitX2 (.leaf ⟨1,2⟩ ⟨23,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,6⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨3,6⟩ ⟨130,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,6⟩ ⟨144,14⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_18 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-360448) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,13⟩ ⟨158,2⟩ ⟨0,-2⟩ 2)) (.leaf ⟨8,9⟩ ⟨170,-12⟩ ⟨-1,-3⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨7,9⟩ ⟨180,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨124,32⟩ ⟨0,-1⟩ 4)) .skip))
private theorem c_19 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-360448) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨72,10⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨58,-4⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨2,7⟩ ⟨156,48⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,6⟩ ⟨144,16⟩ ⟨0,-1⟩ 3) (.splitX2 (.leaf ⟨4,9⟩ ⟨150,-2⟩ ⟨0,-2⟩ 2) (.leaf ⟨1,7⟩ ⟨200,32⟩ ⟨0,0⟩ 2)))))
private theorem c_20 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-360448) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-360448) (950272) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-360448) (950272) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-360448) (950272) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitY2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-360448) (950272) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-294912) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨12,15⟩ ⟨174,-26⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨116,-16⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨88,-3⟩ ⟨0,0⟩ 2)))))
private theorem c_26 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-294912) (933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨14,23⟩ ⟨212,16⟩ ⟨1,-3⟩ 5))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨176,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨112,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨7,11⟩ ⟨132,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨56,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨54,8⟩ ⟨0,0⟩ 3))))
private theorem c_27 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-294912) (933888) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-294912) (933888) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-294912) (966656) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-294912) (950272) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-294912) (950272) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,17⟩ ⟨214,28⟩ ⟨1,-3⟩ 2)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨8,18⟩ ⟨208,46⟩ ⟨1,-2⟩ 2) (.leaf ⟨7,9⟩ ⟨144,2⟩ ⟨1,-1⟩ 2))))) .skip)
private theorem c_32 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-294912) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨160,0⟩ ⟨0,-2⟩ 2)) (.leaf ⟨7,9⟩ ⟨144,2⟩ ⟨0,-1⟩ 3)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,14⟩ ⟨204,74⟩ ⟨1,-1⟩ 2) (.leaf ⟨3,6⟩ ⟨71,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,6⟩ ⟨112,36⟩ ⟨0,-1⟩ 3)) .skip))
private theorem c_33 : checkTwoVarTree true (737280) (606208) (16384) (16384) (-294912) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨45,1⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨140,-16⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,9⟩ ⟨124,16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨56,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,6⟩ ⟨108,-2⟩ ⟨0,0⟩ 5))))
private theorem c_34 : checkTwoVarTree true (770048) (606208) (16384) (16384) (-294912) (950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-294912) (950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨112,36⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨162,-8⟩ ⟨0,-2⟩ 2)))) (.splitY3 (.leaf ⟨8,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨4,9⟩ ⟨160,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨4,9⟩ ⟨176,16⟩ ⟨0,-1⟩ 3))))
private theorem c_36 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-294912) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨160,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨40,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,7⟩ ⟨176,20⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,7⟩ ⟨124,32⟩ ⟨0,0⟩ 3))) (.leaf ⟨2,7⟩ ⟨128,32⟩ ⟨0,0⟩ 4))
private theorem c_37 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-294912) (950272) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-294912) (950272) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-294912) (950272) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-294912) (950272) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitY2 t_31 t_40
private theorem c_41 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-294912) (950272) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_31 c_40
private def t_42 : TwoVarTree := .splitX3 t_24 t_41
private theorem c_42 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-327680) (950272) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_24 c_41
private def t_43 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨46,-8⟩ ⟨0,0⟩ 6)) .skip)))))))
private theorem c_43 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-327680) (1015808) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-327680) (983040) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_15 t_44
private theorem c_45 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-327680) (983040) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_15 c_44
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨214,48⟩ ⟨1,-2⟩ 3)) .skip)))) .skip))
private theorem c_46 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-360448) (950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨204,20⟩ ⟨1,-3⟩ 4))))) .skip)
private theorem c_47 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-360448) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,4⟩ ⟨109,1⟩ ⟨0,-2⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨3,11⟩ ⟨214,56⟩ ⟨1,-3⟩ 3) (.leaf ⟨3,10⟩ ⟨214,52⟩ ⟨1,-2⟩ 3)) (.leaf ⟨3,7⟩ ⟨154,24⟩ ⟨1,-2⟩ 3)))
private theorem c_48 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-360448) (933888) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨212,16⟩ ⟨1,-3⟩ 2)) (.leaf ⟨5,6⟩ ⟨216,-16⟩ ⟨2,-3⟩ 3)) (.leaf ⟨5,6⟩ ⟨216,6⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨3,5⟩ ⟨154,24⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,3⟩ ⟨200,32⟩ ⟨1,-2⟩ 2)))
private theorem c_49 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-360448) (933888) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-360448) (933888) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨100,38⟩ ⟨1,-1⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨154,6⟩ ⟨1,-1⟩ 2)) (.leaf ⟨2,4⟩ ⟨190,4⟩ ⟨0,-1⟩ 7)))))
private theorem c_51 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-360448) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-360448) (950272) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-360448) (950272) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := .splitY2 t_46 t_53
private theorem c_54 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-360448) (950272) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_46 c_53
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,10⟩ ⟨214,32⟩ ⟨1,-2⟩ 5)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨212,16⟩ ⟨2,-3⟩ 2)) (.leaf ⟨5,10⟩ ⟨176,32⟩ ⟨2,-2⟩ 3))))) .skip))
private theorem c_55 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-294912) (950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨4,5⟩ ⟨178,-14⟩ ⟨2,-4⟩ 4)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨218,32⟩ ⟨3,-4⟩ 2)) (.splitX2 (.leaf ⟨4,4⟩ ⟨212,-30⟩ ⟨1,-3⟩ 3) (.leaf ⟨4,3⟩ ⟨176,-16⟩ ⟨1,-2⟩ 2)))))
private theorem c_56 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-311296) (933888) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,10⟩ ⟨212,26⟩ ⟨3,-3⟩ 3)))) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨4,6⟩ ⟨214,28⟩ ⟨2,-5⟩ 3) (.leaf ⟨4,4⟩ ⟨184,-32⟩ ⟨1,-4⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨3,8⟩ ⟨214,68⟩ ⟨3,-3⟩ 3) (.leaf ⟨3,4⟩ ⟨184,0⟩ ⟨2,-3⟩ 2)) (.leaf ⟨4,4⟩ ⟨160,0⟩ ⟨1,-2⟩ 4))))
private theorem c_57 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-278528) (933888) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-294912) (933888) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-294912) (966656) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-294912) (950272) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨7,9⟩ ⟨212,-10⟩ ⟨1,-4⟩ 4) (.leaf ⟨5,10⟩ ⟨214,8⟩ ⟨2,-3⟩ 6)) (.leaf ⟨4,10⟩ ⟨216,58⟩ ⟨2,-3⟩ 4)) (.splitY2 (.leaf ⟨5,10⟩ ⟨204,24⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨144,48⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨214,16⟩ ⟨2,-3⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨5,6⟩ ⟨200,0⟩ ⟨1,-3⟩ 7) (.leaf ⟨3,5⟩ ⟨128,8⟩ ⟨1,-2⟩ 2)))))
private theorem c_61 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-294912) (950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨200,4⟩ ⟨2,-3⟩ 4) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,4⟩ ⟨200,-20⟩ ⟨2,-3⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨1,-2⟩ 3)) (.splitX3 (.leaf ⟨4,5⟩ ⟨214,4⟩ ⟨1,-3⟩ 4) (.leaf ⟨2,4⟩ ⟨176,16⟩ ⟨2,-3⟩ 3)))) (.splitY2 (.leaf ⟨3,5⟩ ⟨148,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,3⟩ ⟨128,32⟩ ⟨1,-1⟩ 4)))
private theorem c_62 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-294912) (950272) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-294912) (950272) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-294912) (950272) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY2 t_55 t_64
private theorem c_65 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-294912) (950272) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_55 c_64
private def t_66 : TwoVarTree := .splitX3 t_54 t_65
private theorem c_66 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-327680) (950272) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_54 c_65
private def t_67 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨132,10⟩ ⟨1,-2⟩ 2))))) .skip))))
private theorem c_67 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-327680) (1015808) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-327680) (983040) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨6,9⟩ ⟨200,4⟩ ⟨0,-2⟩ 3)) (.splitX3 (.leaf ⟨3,5⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨6,9⟩ ⟨162,4⟩ ⟨0,-2⟩ 2)))) .skip)
private theorem c_69 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-360448) (950272) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,15⟩ ⟨200,48⟩ ⟨1,-2⟩ 2))) (.leaf ⟨3,15⟩ ⟨192,86⟩ ⟨2,-2⟩ 4)) .skip) (.splitY2 (.splitY3 (.leaf ⟨4,17⟩ ⟨192,68⟩ ⟨1,-2⟩ 2) .skip) (.splitY3 (.leaf ⟨2,4⟩ ⟨176,32⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨78,6⟩ ⟨1,-2⟩ 2)) (.leaf ⟨8,9⟩ ⟨150,-22⟩ ⟨0,-4⟩ 3)))))
private theorem c_70 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-294912) (950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-327680) (950272) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-327680) (1015808) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-327680) (983040) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨5,9⟩ ⟨204,28⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,8⟩ ⟨204,60⟩ ⟨1,-2⟩ 4)) .skip) (.splitY2 (.splitY3 (.leaf ⟨3,9⟩ ⟨214,72⟩ ⟨0,-2⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨150,-12⟩ ⟨0,-4⟩ 2)))) (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨212,72⟩ ⟨1,0⟩ 3) (.leaf ⟨2,3⟩ ⟨62,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,10⟩ ⟨218,-4⟩ ⟨0,-2⟩ 3))))
private theorem c_74 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-360448) (950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨112,16⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨4,6⟩ ⟨128,16⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨3,5⟩ ⟨120,0⟩ ⟨1,-1⟩ 7) (.leaf ⟨3,5⟩ ⟨120,12⟩ ⟨1,-1⟩ 3))))
private theorem c_75 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-294912) (950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-72⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨3,7⟩ ⟨154,12⟩ ⟨0,-2⟩ 2) (.leaf ⟨1,5⟩ ⟨200,72⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨2,7⟩ ⟨112,56⟩ ⟨0,0⟩ 2) (.leaf ⟨1,5⟩ ⟨200,72⟩ ⟨1,-2⟩ 3)))
private theorem c_76 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-294912) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-294912) (950272) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-327680) (950272) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,6⟩ ⟨160,0⟩ ⟨1,-1⟩ 5) .skip))))
private theorem c_79 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-327680) (1015808) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-327680) (983040) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_73 t_80
private theorem c_81 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-327680) (983040) (65536) (65536) t_81 = true := combine_splitY2 (by decide) c_73 c_80
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨144,-14⟩ ⟨0,-2⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,9⟩ ⟨212,2⟩ ⟨0,-1⟩ 2)))) (.splitY3 (.leaf ⟨1,2⟩ ⟨41,4⟩ ⟨0,0⟩ 5) (.leaf ⟨3,9⟩ ⟨200,8⟩ ⟨0,-1⟩ 3))) (.splitY2 (.leaf ⟨1,7⟩ ⟨160,40⟩ ⟨0,0⟩ 6) (.leaf ⟨1,5⟩ ⟨146,48⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-360448) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨184,56⟩ ⟨0,0⟩ 3) (.leaf ⟨3,9⟩ ⟨184,28⟩ ⟨0,-1⟩ 4)) (.splitY3 (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,4⟩ ⟨72,16⟩ ⟨0,0⟩ 5) (.leaf ⟨2,5⟩ ⟨116,32⟩ ⟨0,0⟩ 3)))) (.leaf ⟨5,6⟩ ⟨184,0⟩ ⟨0,0⟩ 4))
private theorem c_83 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-294912) (950272) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-327680) (950272) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨176,16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨164,24⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.leaf ⟨2,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,5⟩ ⟨160,40⟩ ⟨0,0⟩ 3))))
private theorem c_85 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-327680) (1015808) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-327680) (983040) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨186,42⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,4⟩ ⟨96,26⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,7⟩ ⟨192,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,3⟩ ⟨144,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨120,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,7⟩ ⟨176,24⟩ ⟨0,0⟩ 2)))
private theorem c_87 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-327680) (950272) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨128,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,5⟩ ⟨170,52⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨112,18⟩ ⟨0,0⟩ 5) (.leaf ⟨1,5⟩ ⟨144,38⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨1,5⟩ ⟨160,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,6⟩ ⟨200,-30⟩ ⟨0,0⟩ 3)))
private theorem c_88 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-327680) (1015808) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-327680) (983040) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-327680) (983040) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitX2 t_81 t_90
private theorem c_91 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-327680) (983040) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_81 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨144,16⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨154,0⟩ ⟨1,-2⟩ 5))) (.leaf ⟨0,6⟩ ⟨212,84⟩ ⟨1,-2⟩ 7)) (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨70,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨3,6⟩ ⟨184,10⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,3⟩ ⟨62,6⟩ ⟨0,0⟩ 6)))
private theorem c_92 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-360448) (950272) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,5⟩ ⟨120,0⟩ ⟨1,-1⟩ 7)) (.splitY3 (.leaf ⟨3,6⟩ ⟨176,48⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨212,32⟩ ⟨1,-1⟩ 5))) (.splitY2 (.leaf ⟨2,3⟩ ⟨69,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨4,7⟩ ⟨176,28⟩ ⟨0,0⟩ 3)))
private theorem c_93 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-294912) (950272) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-327680) (950272) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨144,16⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨4,5⟩ ⟨184,-16⟩ ⟨1,-3⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨136,24⟩ ⟨0,-1⟩ 5) .skip) (.leaf ⟨1,3⟩ ⟨144,40⟩ ⟨0,0⟩ 4))))
private theorem c_95 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-327680) (1015808) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-327680) (983040) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨140,32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,3⟩ ⟨208,48⟩ ⟨1,-2⟩ 3)) (.leaf ⟨4,5⟩ ⟨202,12⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨2,2⟩ ⟨63,-5⟩ ⟨0,-1⟩ 2) (.leaf ⟨4,5⟩ ⟨184,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨176,32⟩ ⟨0,0⟩ 3)))
private theorem c_97 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-327680) (950272) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨160,40⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,3⟩ ⟨144,48⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨176,72⟩ ⟨3,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨144,56⟩ ⟨0,0⟩ 5)) (.leaf ⟨4,5⟩ ⟨200,0⟩ ⟨0,0⟩ 3)))
private theorem c_98 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-327680) (1015808) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-327680) (983040) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-327680) (983040) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,7⟩ ⟨184,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨4,7⟩ ⟨176,40⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨176,84⟩ ⟨0,0⟩ 5) (.leaf ⟨5,7⟩ ⟨208,-20⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,7⟩ ⟨192,2⟩ ⟨0,0⟩ 3) (.leaf ⟨5,7⟩ ⟨200,0⟩ ⟨0,0⟩ 2))))
private theorem c_101 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-327680) (983040) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨192,12⟩ ⟨0,0⟩ 3) (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨204,-4⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨4,5⟩ ⟨200,20⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_102 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-327680) (983040) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-327680) (983040) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-327680) (983040) (65536) (65536) t_104 = true := combine_splitX2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitY2 t_91 t_104
private theorem c_105 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-327680) (983040) (65536) (65536) t_105 = true := combine_splitY2 (by decide) c_91 c_104
private def t_106 : TwoVarTree := .splitX2 t_68 t_105
private theorem c_106 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-327680) (983040) (65536) (65536) t_106 = true := combine_splitX2 (by decide) c_68 c_105
private def t_107 : TwoVarTree := .splitY2 t_45 t_106
private theorem c_107 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-327680) (983040) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_45 c_106
private def t_108 : TwoVarTree := .splitX3 t_14 t_107
private theorem c_108 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-393216) (983040) (131072) (65536) t_108 = true := combine_splitX3 (by decide) c_14 c_107

def s3_tree_304 : TwoVarTree := t_108
theorem s3_cert_304 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-393216) (983040) (131072) (65536) s3_tree_304 = true := c_108

end DualSmale
