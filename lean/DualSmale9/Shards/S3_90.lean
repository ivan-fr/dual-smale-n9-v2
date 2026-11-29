import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨168,-44⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨192,-48⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_0 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨14,-7⟩ 5)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨160,-34⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_5 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-655360) (589824) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨176,-8⟩ ⟨10,-5⟩ 2)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_7 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)))
private theorem c_8 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨53,-20⟩ 3) (.leaf ⟨0,0⟩ ⟨43,18⟩ ⟨64,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨29,-12⟩ 5) .skip)) (.splitY3 (.splitX3 (.leafQ3 7) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_9 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2))
private theorem c_11 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨140,-51⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨29,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨87,-34⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨12,-5⟩ 2)))
private theorem c_12 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-720896) (753664) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitX2 t_7 t_14
private theorem c_15 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 1))) .skip)
private theorem c_16 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨-1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)) (.leafQ3 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨176,-56⟩ ⟨2,-1⟩ 2))))
private theorem c_17 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-655360) (720896) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitY3 t_6 t_19
private theorem c_20 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-655360) (655360) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_6 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (-655360) (655360) (131072) (131072) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-655360) (655360) (131072) (131072) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨3,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_23 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨2,-1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,60⟩ ⟨4,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,64⟩ ⟨2,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨4,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨8,-3⟩ 2)))
private theorem c_24 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-720896) (622592) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨196,-44⟩ ⟨4,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨6,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_26 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨214,32⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨200,-76⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,52⟩ ⟨4,-5⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨57,-5⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨126,16⟩ ⟨9,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨216,74⟩ ⟨5,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨4,-5⟩ 6)))
private theorem c_29 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-753664) (622592) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-22⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨9,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,6⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨212,26⟩ ⟨3,-6⟩ 4)))
private theorem c_30 : checkTwoVarTree true (-278528) (925696) (16384) (8192) (-753664) (622592) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨184,8⟩ ⟨4,-5⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨126,16⟩ ⟨9,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_31 : checkTwoVarTree true (-278528) (942080) (16384) (8192) (-753664) (622592) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-753664) (622592) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-753664) (622592) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨214,-4⟩ ⟨1,-1⟩ 3))
private theorem c_34 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-720896) (622592) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_28 t_35
private theorem c_36 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_28 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨140,-4⟩ ⟨3,-3⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨218,74⟩ ⟨7,-4⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨5,-4⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨2,-1⟩ 4)))
private theorem c_37 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_40 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-655360) (589824) (131072) (65536) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨7,-5⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,-22⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-48⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨106,-22⟩ ⟨1,-1⟩ 3))))
private theorem c_42 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-753664) (688128) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨150,30⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7)))
private theorem c_43 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨58,0⟩ ⟨7,-3⟩ 3) .skip)) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,12⟩ ⟨10,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨3,-3⟩ 8)) (.leaf ⟨0,0⟩ ⟨150,34⟩ ⟨3,-1⟩ 4))))
private theorem c_45 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨6,-5⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 3)))
private theorem c_47 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨51,-22⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨13,-6⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_48 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-720896) (753664) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,80⟩ ⟨2,-1⟩ 4)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-14⟩ ⟨5,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨114,-18⟩ ⟨4,-11⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-2⟩ ⟨1,-1⟩ 4)) .skip)))
private theorem c_51 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-753664) (688128) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨216,-36⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨214,-36⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨1,0⟩ 7)))
private theorem c_52 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨2,-1⟩ 6))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-52⟩ ⟨2,-3⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,-1⟩ 2)) .skip))))
private theorem c_54 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,72⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨148,2⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨210,-36⟩ ⟨4,-5⟩ 3))
private theorem c_56 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨142,-32⟩ ⟨3,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨102,-20⟩ ⟨4,-11⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,64⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-2⟩ 6)))
private theorem c_57 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-753664) (688128) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 4))
private theorem c_59 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-688128) (688128) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨168,24⟩ ⟨13,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨13,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨152,-32⟩ ⟨8,-13⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-44⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-60⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨3,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨208,-60⟩ ⟨2,-3⟩ 3))))
private theorem c_61 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-720896) (753664) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_55 t_62
private theorem c_63 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_55 c_62
private def t_64 : TwoVarTree := .splitX2 t_50 t_63
private theorem c_64 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_50 c_63
private def t_65 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,2⟩ ⟨208,-22⟩ ⟨1,-1⟩ 2))
private theorem c_65 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨10,-5⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 4) (.leafQ3 3)) (.leafQ3 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leafQ3 6)))
private theorem c_66 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_68 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨4,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 3))
private theorem c_70 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨208,-24⟩ ⟨4,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,-2⟩ ⟨3,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-40⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8))) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 6)))
private theorem c_71 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨40,-4⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_72 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨3,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4)))
private theorem c_75 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_77 = true := combine_splitX2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := .splitX3 t_64 t_77
private theorem c_78 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-655360) (720896) (131072) (65536) t_78 = true := combine_splitX3 (by decide) c_64 c_77
private def t_79 : TwoVarTree := .splitY3 t_41 t_78
private theorem c_79 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-655360) (655360) (131072) (131072) t_79 = true := combine_splitY3 (by decide) c_41 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_80 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨5,-2⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_81 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-720896) (589824) (65536) (65536) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_83 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-589824) (589824) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-655360) (589824) (131072) (65536) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨14,-7⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)))) .skip)
private theorem c_85 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨3,-2⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨4,-3⟩ 2)))
private theorem c_86 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨13,-7⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨13,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨6,-5⟩ 3)))
private theorem c_87 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .skip
private theorem c_89 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_85 t_90
private theorem c_91 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-720896) (720896) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_85 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2) (.leaf ⟨-1,2⟩ ⟨168,-40⟩ ⟨0,0⟩ 3))) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))) .skip))
private theorem c_92 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-589824) (720896) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-655360) (720896) (131072) (65536) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY3 t_84 t_93
private theorem c_94 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-655360) (655360) (131072) (131072) t_94 = true := combine_splitY3 (by decide) c_84 c_93
private def t_95 : TwoVarTree := .splitY2 t_79 t_94
private theorem c_95 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-655360) (655360) (131072) (131072) t_95 = true := combine_splitY2 (by decide) c_79 c_94
private def t_96 : TwoVarTree := .splitX2 t_22 t_95
private theorem c_96 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-655360) (655360) (131072) (131072) t_96 = true := combine_splitX2 (by decide) c_22 c_95

def s3_tree_90 : TwoVarTree := t_96
theorem s3_cert_90 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-655360) (655360) (131072) (131072) s3_tree_90 = true := c_96

end DualSmale
