import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-4,7⟩ ⟨200,28⟩ ⟨0,0⟩ 2) (.leaf ⟨-4,7⟩ ⟨192,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨-4,7⟩ ⟨204,20⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨-3,7⟩ ⟨200,24⟩ ⟨0,0⟩ 2) (.leaf ⟨-3,7⟩ ⟨200,24⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨200,24⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨-7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-65536) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,3⟩ ⟨200,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨2,3⟩ ⟨200,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_2 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-65536) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-65536) (819200) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (819200) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-98304) (868352) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 5)) (.leafQ3 5))
private theorem c_6 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-98304) (868352) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨36,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨36,-6⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-2⟩ 3))
private theorem c_7 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-114688) (860160) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨-6,11⟩ ⟨176,48⟩ ⟨8,0⟩ 5) (.leaf ⟨-6,11⟩ ⟨168,46⟩ ⟨19,1⟩ 4))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))
private theorem c_8 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-114688) (876544) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-114688) (868352) (16384) (16384) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 3)) (.leafQ3 6)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨-5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leafQ3 6)))
private theorem c_10 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-81920) (868352) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-98304) (868352) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-98304) (868352) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-98304) (868352) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-98304) (901120) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 5))
private theorem c_15 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-98304) (901120) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.splitX3 (.splitY3 (.leaf ⟨-9,22⟩ ⟨0,0⟩ ⟨104,0⟩ 3) .skip) (.leaf ⟨-4,11⟩ ⟨0,0⟩ ⟨58,-4⟩ 5))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-2⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 8))))
private theorem c_16 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-114688) (901120) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 6) (.leafQ3 3))) (.leafQ3 6)) (.splitY2 .skip (.leafQ3 6)))
private theorem c_17 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-81920) (901120) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-98304) (901120) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-98304) (901120) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitY2 t_14 t_19
private theorem c_20 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-98304) (901120) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitY3 t_13 t_20
private theorem c_21 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-98304) (884736) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 2)) (.splitY2 (.leafQ3 5) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_22 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-32768) (868352) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_23 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-32768) (901120) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-32768) (884736) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-65536) (884736) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨1,11⟩ ⟨88,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,12⟩ ⟨116,-16⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-18,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,6⟩ ⟨59,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨72,-8⟩ ⟨0,0⟩ 3))))) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,11⟩ ⟨110,-8⟩ ⟨0,0⟩ 3))))) .skip) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨112,-12⟩ ⟨0,0⟩ 3)))))))))
private theorem c_26 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-98304) (884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (163840) (819200) (32768) (32768) (-32768) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-15,-127⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨-52,-117⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-3,13⟩ ⟨0,0⟩ ⟨36,-6⟩ 4) (.leaf ⟨-7,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leaf ⟨2,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,4⟩ ⟨96,-8⟩ ⟨0,0⟩ 3))))))
private theorem c_28 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-32768) (868352) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨76,-8⟩ ⟨0,0⟩ 5)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨86,-12⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_29 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-32768) (901120) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-32768) (884736) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-32768) (884736) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitX3 t_26 t_31
private theorem c_32 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-65536) (884736) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,3⟩ ⟨37,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,10⟩ ⟨160,56⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨36,-3⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨39,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,11⟩ ⟨152,32⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨0,3⟩ ⟨82,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨-6,23⟩ ⟨11,3⟩ ⟨128,-4⟩ 3))) .skip)))
private theorem c_33 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-98304) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨160,-28⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨62,-9⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨38,-4⟩ ⟨0,0⟩ 3))))) (.splitY3 (.leaf ⟨1,4⟩ ⟨168,-32⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-5,11⟩ ⟨162,48⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,11⟩ ⟨162,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,11⟩ ⟨186,32⟩ ⟨0,0⟩ 7))))
private theorem c_34 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-98304) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-98304) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨63,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨200,-28⟩ ⟨9,-4⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨9,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_36 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-98304) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-98304) (884736) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨176,-16⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-2⟩ 3)))
private theorem c_38 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-49152) (868352) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,4⟩ ⟨200,0⟩ ⟨11,-3⟩ 3)) (.leafQ3 6)))
private theorem c_39 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-16384) (868352) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-32768) (868352) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-5,11⟩ ⟨120,24⟩ ⟨33,-2⟩ 7) (.leafQ3 3)) (.splitX3 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨67,-2⟩ ⟨0,0⟩ 6))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))
private theorem c_41 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-49152) (892928) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨35,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨1,12⟩ ⟨176,-14⟩ ⟨31,-11⟩ 6) .skip))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 3)))
private theorem c_42 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-49152) (909312) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-49152) (901120) (16384) (16384) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨37,-2⟩ ⟨0,0⟩ 5) (.leafQ3 3))) (.leafQ3 7)) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 7) .skip) (.leafQ3 3))) (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_44 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-16384) (901120) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-32768) (901120) (32768) (16384) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_40 t_45
private theorem c_46 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-32768) (884736) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitX3 t_37 t_46
private theorem c_47 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-65536) (884736) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_37 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨200,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨130,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨126,0⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨1,12⟩ ⟨144,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,12⟩ ⟨140,-12⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-5,11⟩ ⟨184,48⟩ ⟨0,0⟩ 8) (.leaf ⟨0,4⟩ ⟨83,-12⟩ ⟨0,0⟩ 4))))
private theorem c_48 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-98304) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨132,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨72,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,6⟩ ⟨70,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,6⟩ ⟨76,-9⟩ ⟨0,0⟩ 3) (.leaf ⟨1,6⟩ ⟨78,-15⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨200,-76⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,4⟩ ⟨74,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,9⟩ ⟨216,58⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-98304) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-98304) (884736) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨160,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨160,-20⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,2⟩ ⟨67,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨0,2⟩ ⟨67,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨35,0⟩ ⟨0,0⟩ 3))))
private theorem c_51 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-32768) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨136,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-4,11⟩ ⟨152,40⟩ ⟨0,0⟩ 3) (.leaf ⟨1,6⟩ ⟨94,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨35,0⟩ ⟨0,0⟩ 4)))
private theorem c_52 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-32768) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-32768) (884736) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-65536) (884736) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨35,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨-1,4⟩ ⟨200,72⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨3,-1⟩ 3)))
private theorem c_55 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-98304) (884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨204,4⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨204,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 3)))
private theorem c_56 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-32768) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-65536) (884736) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-65536) (884736) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitX2 t_47 t_58
private theorem c_59 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-65536) (884736) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_47 c_58
private def t_60 : TwoVarTree := .splitY2 t_32 t_59
private theorem c_60 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-65536) (884736) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_32 c_59
private def t_61 : TwoVarTree := .splitX2 t_25 t_60
private theorem c_61 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-65536) (884736) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_25 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2)))
private theorem c_62 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-98304) (868352) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-4⟩ 4) (.leafQ3 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 3) (.leafQ3 3))))
private theorem c_63 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-98304) (901120) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-98304) (884736) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-32768) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-65536) (884736) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-12⟩ ⟨1,-1⟩ 2)))
private theorem c_67 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-65536) (884736) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-65536) (884736) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨7,-3⟩ 3) (.leafQ3 4))) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 3)))
private theorem c_69 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-65536) (884736) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-2⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_70 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-65536) (884736) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-65536) (884736) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-28⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨3,-2⟩ 2)))
private theorem c_72 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-65536) (884736) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-65536) (884736) (65536) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_68 t_73
private theorem c_74 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-65536) (884736) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := .splitY2 t_61 t_74
private theorem c_75 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (884736) (65536) (32768) t_75 = true := combine_splitY2 (by decide) c_61 c_74
private def t_76 : TwoVarTree := .splitY3 t_4 t_75
private theorem c_76 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (851968) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_4 c_75

def s3_tree_291 : TwoVarTree := t_76
theorem s3_cert_291 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (851968) (65536) (65536) s3_tree_291 = true := c_76

end DualSmale
