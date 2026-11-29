import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨29,0⟩ ⟨-1,-37⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨28,1⟩ ⟨1,-32⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨-10,109⟩ ⟨160,16⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨52,0⟩ ⟨-5,-76⟩ ⟨0,0⟩ 5)))))))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-753664) (557056) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨8,119⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨18,-135⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-753664) (540672) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨56,0⟩ ⟨5,-72⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-7,109⟩ ⟨152,0⟩ ⟨0,0⟩ 6) (.leaf ⟨24,-4⟩ ⟨-8,-35⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,0⟩ ⟨7,-154⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-753664) (540672) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-23,-126⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,89⟩ ⟨136,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-6,79⟩ ⟨128,6⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨126,34⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,31⟩ ⟨160,-36⟩ ⟨0,-1⟩ 4)))
private theorem c_3 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-753664) (540672) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-753664) (540672) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-753664) (540672) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,57⟩ ⟨152,-32⟩ ⟨0,-1⟩ 5)))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-5,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-14⟩ ⟨-28,-157⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨-3,99⟩ ⟨144,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨52,0⟩ ⟨-2,-83⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨96,-12⟩ ⟨-32,-165⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,5⟩ ⟨208,56⟩ ⟨1,-3⟩ 5))))))
private theorem c_6 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-753664) (573440) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-753664) (557056) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-753664) (557056) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,0⟩ ⟨-5,-150⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨0,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,91⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-2,32⟩ ⟨65,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨90,18⟩ ⟨17,-144⟩ ⟨0,0⟩ 6) (.leaf ⟨-8,93⟩ ⟨158,-2⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,15⟩ ⟨114,-24⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨2,61⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,63⟩ ⟨128,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨-11,66⟩ ⟨150,26⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-753664) (540672) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-9,61⟩ ⟨128,2⟩ ⟨0,0⟩ 4))) .skip) (.splitY2 (.splitX2 (.leaf ⟨48,12⟩ ⟨13,-84⟩ ⟨0,0⟩ 4) (.leaf ⟨48,0⟩ ⟨-9,-88⟩ ⟨0,0⟩ 3)) (.leaf ⟨-11,64⟩ ⟨144,14⟩ ⟨0,0⟩ 5)))
private theorem c_11 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-753664) (573440) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-753664) (557056) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,4⟩ ⟨218,90⟩ ⟨1,-4⟩ 7) (.leaf ⟨0,2⟩ ⟨216,90⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,12⟩ ⟨218,56⟩ ⟨3,-1⟩ 1))) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨140,60⟩ ⟨2,-9⟩ 3) .skip) (.leaf ⟨0,1⟩ ⟨136,72⟩ ⟨2,-9⟩ 5))) (.leaf ⟨0,2⟩ ⟨202,72⟩ ⟨1,-2⟩ 3)))
private theorem c_14 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-753664) (557056) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-3,23⟩ ⟨164,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨-3,41⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨136,32⟩ ⟨0,-1⟩ 2))
private theorem c_15 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-753664) (540672) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨170,86⟩ ⟨3,-9⟩ 2)) (.leaf ⟨0,1⟩ ⟨154,40⟩ ⟨-1,-5⟩ 2)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,38⟩ ⟨-1,-5⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨148,40⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨118,32⟩ ⟨-1,-5⟩ 4))) (.leaf ⟨0,1⟩ ⟨180,64⟩ ⟨2,-9⟩ 4)) (.leaf ⟨-1,2⟩ ⟨214,90⟩ ⟨1,-2⟩ 3))
private theorem c_16 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-753664) (573440) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-753664) (557056) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-753664) (557056) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨120,-28⟩ ⟨0,-1⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨1,62⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨3,22⟩ ⟨142,-40⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨154,66⟩ ⟨0,-3⟩ 5))) (.splitY3 (.leaf ⟨1,42⟩ ⟨136,-18⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨138,34⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,8⟩ ⟨176,-16⟩ ⟨0,-1⟩ 2))))
private theorem c_19 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-753664) (557056) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-753664) (557056) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_13 t_20
private theorem c_21 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-5,90⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,32⟩ ⟨68,2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,37⟩ ⟨126,-18⟩ ⟨0,-1⟩ 4))) (.splitX2 (.leaf ⟨-1,44⟩ ⟨148,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,31⟩ ⟨64,-4⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (344064) (860160) (16384) (8192) (-753664) (557056) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨-1,16⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-7,38⟩ ⟨124,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨-8,61⟩ ⟨146,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,4⟩ ⟨84,12⟩ ⟨0,-1⟩ 4)))
private theorem c_23 : checkTwoVarTree true (344064) (876544) (16384) (8192) (-753664) (557056) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-11,62⟩ ⟨128,18⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨106,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨218,90⟩ ⟨3,-3⟩ 3) (.leaf ⟨1,4⟩ ⟨218,90⟩ ⟨2,-3⟩ 4)) (.leaf ⟨-9,64⟩ ⟨144,8⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (376832) (860160) (16384) (8192) (-753664) (557056) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨3,4⟩ ⟨134,-40⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨-13,63⟩ ⟨152,4⟩ ⟨0,0⟩ 5) (.leaf ⟨4,15⟩ ⟨136,-40⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-4⟩ 4)))
private theorem c_26 : checkTwoVarTree true (376832) (876544) (16384) (8192) (-753664) (557056) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-753664) (557056) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-753664) (557056) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,41⟩ ⟨140,-4⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨-4,23⟩ ⟨136,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-4⟩ 3))) (.leaf ⟨-1,11⟩ ⟨120,16⟩ ⟨1,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨2,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,1⟩ ⟨128,16⟩ ⟨0,-1⟩ 4)))
private theorem c_29 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-753664) (557056) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_21 t_30
private theorem c_31 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-753664) (557056) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_21 c_30
private def t_32 : TwoVarTree := .splitY2 t_8 t_31
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-753664) (557056) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_8 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 2))))
private theorem c_33 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-688128) (557056) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,28⟩ ⟨104,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨0,-1⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨-1,34⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,21⟩ ⟨66,-2⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨-1,-1⟩ 6))))
private theorem c_34 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-688128) (557056) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-688128) (557056) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (557056) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,39⟩ ⟨130,-18⟩ ⟨0,-1⟩ 5)) (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨218,52⟩ ⟨1,-4⟩ 5))))))) .skip))
private theorem c_37 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-753664) (622592) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨112,32⟩ ⟨-1,-5⟩ 4) (.leaf ⟨-2,5⟩ ⟨142,66⟩ ⟨1,-1⟩ 2)))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,22⟩ ⟨140,-40⟩ ⟨0,-1⟩ 3))) .skip) (.splitX2 (.leaf ⟨0,3⟩ ⟨84,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨148,56⟩ ⟨1,-10⟩ 5)))))
private theorem c_38 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-770048) (606208) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨-2,5⟩ ⟨150,62⟩ ⟨1,-2⟩ 3) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,61⟩ ⟨140,-18⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨-9,62⟩ ⟨136,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,3⟩ ⟨86,-44⟩ ⟨0,-1⟩ 3)))))
private theorem c_39 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-737280) (606208) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,1⟩ ⟨116,70⟩ ⟨1,-5⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨156,72⟩ ⟨2,-11⟩ 3))) (.leaf ⟨-1,4⟩ ⟨186,38⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,3⟩ ⟨178,70⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨2,23⟩ ⟨144,-40⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨200,64⟩ ⟨0,-7⟩ 4)))
private theorem c_40 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-737280) (606208) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-737280) (606208) (16384) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-753664) (606208) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨144,56⟩ ⟨2,-11⟩ 5) (.leaf ⟨0,1⟩ ⟨160,78⟩ ⟨1,-11⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨164,80⟩ ⟨1,-12⟩ 3))))) (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,22⟩ ⟨136,-28⟩ ⟨0,-1⟩ 3)) .skip) (.leaf ⟨2,3⟩ ⟨76,-44⟩ ⟨0,-1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨144,52⟩ ⟨0,-11⟩ 5) (.leaf ⟨0,1⟩ ⟨176,32⟩ ⟨0,-11⟩ 4)) (.leaf ⟨0,1⟩ ⟨166,42⟩ ⟨-1,-11⟩ 4))))))
private theorem c_43 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-753664) (638976) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-753664) (622592) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,21⟩ ⟨128,-32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨96,-36⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨100,-48⟩ ⟨0,-1⟩ 4)))))
private theorem c_45 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-770048) (606208) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨76,-12⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,39⟩ ⟨130,-20⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,59⟩ ⟨120,-24⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-7,62⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,22⟩ ⟨134,-24⟩ ⟨0,-1⟩ 3)))
private theorem c_46 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-737280) (606208) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨154,58⟩ ⟨1,-4⟩ 6) (.leaf ⟨0,2⟩ ⟨154,72⟩ ⟨1,-4⟩ 5)) (.leaf ⟨0,4⟩ ⟨148,62⟩ ⟨1,-2⟩ 4)) (.leaf ⟨3,23⟩ ⟨158,-38⟩ ⟨0,-1⟩ 4))
private theorem c_47 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-737280) (606208) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-737280) (606208) (16384) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-753664) (606208) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-4,21⟩ ⟨120,-6⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,16⟩ ⟨116,-36⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨3,20⟩ ⟨72,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-2,-9⟩ 4))) (.splitX3 (.leaf ⟨3,5⟩ ⟨116,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-3⟩ 3)))
private theorem c_50 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-753664) (606208) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,23⟩ ⟨144,-44⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨154,74⟩ ⟨1,-2⟩ 3)) (.leaf ⟨-1,2⟩ ⟨216,90⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,86⟩ ⟨1,-2⟩ 3))
private theorem c_51 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-753664) (606208) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-753664) (606208) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-753664) (606208) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨3,6⟩ ⟨104,-50⟩ ⟨0,-1⟩ 3) (.splitY2 (.splitX3 .skip (.leaf ⟨-3,25⟩ ⟨100,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,7⟩ ⟨114,-22⟩ ⟨0,-1⟩ 2)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨218,90⟩ ⟨3,-2⟩ 2) .skip) (.leaf ⟨1,2⟩ ⟨98,-32⟩ ⟨0,-1⟩ 5))))
private theorem c_54 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-770048) (638976) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,22⟩ ⟨130,-24⟩ ⟨0,-1⟩ 3)))) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨216,72⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,7⟩ ⟨218,90⟩ ⟨2,-1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨218,72⟩ ⟨2,-1⟩ 3)))))
private theorem c_55 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-737280) (638976) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-3,22⟩ ⟨134,-14⟩ ⟨0,-1⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨76,-6⟩ ⟨0,-1⟩ 2) (.leaf ⟨-2,39⟩ ⟨136,-8⟩ ⟨0,0⟩ 5))) (.leaf ⟨3,7⟩ ⟨128,-56⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨206,76⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,2⟩ ⟨218,84⟩ ⟨1,-2⟩ 2)))
private theorem c_56 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-737280) (638976) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-737280) (638976) (16384) (16384) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-753664) (638976) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY3 t_53 t_58
private theorem c_59 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-753664) (622592) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitX2 t_44 t_59
private theorem c_60 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-753664) (622592) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_44 c_59
private def t_61 : TwoVarTree := .splitY2 t_37 t_60
private theorem c_61 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-753664) (622592) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_37 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨120,2⟩ ⟨7,-132⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨102,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨48,0⟩ ⟨-1,-74⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨3,68⟩ ⟨148,0⟩ ⟨0,-1⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨-5,41⟩ ⟨64,2⟩ ⟨0,0⟩ 7) (.leaf ⟨-13,84⟩ ⟨138,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨6,47⟩ ⟨84,-8⟩ ⟨0,0⟩ 3)))))
private theorem c_62 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-688128) (606208) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨96,14⟩ ⟨9,-164⟩ ⟨0,0⟩ 7) (.leaf ⟨80,-8⟩ ⟨-28,-143⟩ ⟨0,0⟩ 5))))))
private theorem c_63 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-688128) (638976) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-688128) (622592) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨112,-12⟩ ⟨1,-143⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨12,107⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨11,108⟩ ⟨152,-20⟩ ⟨0,0⟩ 5)) (.leaf ⟨9,83⟩ ⟨128,2⟩ ⟨0,0⟩ 4))))
private theorem c_65 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-688128) (606208) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨96,-16⟩ ⟨-26,-141⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,-4⟩ ⟨4,-151⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,63⟩ ⟨128,8⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-688128) (606208) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-3,86⟩ ⟨136,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-12⟩ ⟨-25,-167⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,29⟩ ⟨152,-40⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨216,84⟩ ⟨1,-4⟩ 6) (.leaf ⟨-1,3⟩ ⟨218,90⟩ ⟨1,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨94,16⟩ ⟨0,-1⟩ 4)))
private theorem c_67 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-688128) (606208) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-688128) (606208) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-688128) (606208) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-1,3⟩ ⟨218,90⟩ ⟨1,-5⟩ 3) .skip)) (.splitY2 (.leaf ⟨-1,41⟩ ⟨138,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨-5,60⟩ ⟨128,-8⟩ ⟨0,0⟩ 4))))))
private theorem c_70 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-704512) (638976) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-15,-127⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-9,85⟩ ⟨136,6⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨52,8⟩ ⟨5,-98⟩ ⟨0,0⟩ 4) (.leaf ⟨0,6⟩ ⟨218,58⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨92,-16⟩ ⟨-35,-158⟩ ⟨0,0⟩ 4) (.leaf ⟨-9,75⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,4⟩ ⟨154,14⟩ ⟨0,-3⟩ 3))))
private theorem c_71 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-671744) (638976) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-688128) (638976) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY3 t_69 t_72
private theorem c_73 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-688128) (622592) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX2 t_64 t_73
private theorem c_74 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_64 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨0,45⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,0⟩ ⟨-3,-158⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨0,15⟩ ⟨32,0⟩ ⟨0,0⟩ 5))))
private theorem c_75 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-688128) (622592) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨218,52⟩ ⟨1,-3⟩ 4) (.leaf ⟨-1,3⟩ ⟨218,50⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,4⟩ ⟨218,32⟩ ⟨1,-4⟩ 2)))
private theorem c_76 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-688128) (622592) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-688128) (622592) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,44⟩ ⟨154,-26⟩ ⟨0,-1⟩ 3) (.leaf ⟨-8,45⟩ ⟨152,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-2,5⟩ ⟨218,64⟩ ⟨-1,-5⟩ 4)) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-10,59⟩ ⟨180,4⟩ ⟨0,-1⟩ 4)) .skip) (.splitX2 (.leaf ⟨-1,4⟩ ⟨154,32⟩ ⟨-1,-4⟩ 6) (.leaf ⟨-1,4⟩ ⟨218,70⟩ ⟨-1,-6⟩ 6))))
private theorem c_78 : checkTwoVarTree true (311296) (860160) (16384) (8192) (-688128) (622592) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨3,23⟩ ⟨152,-26⟩ ⟨0,-1⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨144,36⟩ ⟨-1,-11⟩ 4) .skip) (.leaf ⟨-1,4⟩ ⟨218,60⟩ ⟨-1,-7⟩ 3)) (.leaf ⟨2,3⟩ ⟨80,-40⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-2,9⟩ ⟨218,40⟩ ⟨0,-3⟩ 3)))
private theorem c_79 : checkTwoVarTree true (311296) (876544) (16384) (8192) (-688128) (622592) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-688128) (622592) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨218,50⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,3⟩ ⟨218,20⟩ ⟨0,-4⟩ 4)) (.leaf ⟨-1,3⟩ ⟨218,66⟩ ⟨0,-4⟩ 6)) (.splitY2 (.leaf ⟨-1,5⟩ ⟨218,90⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,7⟩ ⟨150,-16⟩ ⟨1,-1⟩ 4)))
private theorem c_82 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-688128) (622592) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,9⟩ ⟨204,54⟩ ⟨2,-1⟩ 2) .skip) (.leaf ⟨-12,61⟩ ⟨144,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,4⟩ ⟨218,42⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨2,9⟩ ⟨142,-14⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,3⟩ ⟨86,-6⟩ ⟨0,-1⟩ 6) (.leaf ⟨4,8⟩ ⟨218,-8⟩ ⟨1,-3⟩ 2))))
private theorem c_84 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-688128) (622592) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨128,-68⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨218,90⟩ ⟨1,-5⟩ 4) (.leaf ⟨3,3⟩ ⟨96,-52⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,8⟩ ⟨132,-64⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,3⟩ ⟨154,6⟩ ⟨0,-3⟩ 3))
private theorem c_85 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-688128) (622592) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.leaf ⟨3,8⟩ ⟨218,12⟩ ⟨1,-3⟩ 5) (.splitY2 (.leaf ⟨1,2⟩ ⟨148,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨176,32⟩ ⟨0,-1⟩ 3)))
private theorem c_87 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-688128) (622592) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_83 t_88
private theorem c_89 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-688128) (622592) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitY2 t_74 t_89
private theorem c_90 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-688128) (622592) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_74 c_89
private def t_91 : TwoVarTree := .splitX3 t_61 t_90
private theorem c_91 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (622592) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_61 c_90
private def t_92 : TwoVarTree := .splitY3 t_36 t_91
private theorem c_92 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_36 c_91

def s3_tree_249 : TwoVarTree := t_92
theorem s3_cert_249 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) s3_tree_249 = true := c_92

end DualSmale
