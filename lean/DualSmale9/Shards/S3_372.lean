import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (589824) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨50,6⟩ ⟨8,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree true (131072) (983040) (131072) (65536) (589824) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (131072) (917504) (131072) (131072) (589824) (557056) (65536) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_3 : checkTwoVarTree true (65536) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,-111⟩ 2))))
private theorem c_4 : checkTwoVarTree true (65536) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_5 : checkTwoVarTree true (65536) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (65536) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (65536) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (196608) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨33,-55⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-55⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-79⟩ 1) (.leaf ⟨35,34⟩ ⟨0,0⟩ ⟨128,0⟩ 2)))))
private theorem c_9 : checkTwoVarTree true (196608) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨61,-113⟩ 2) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_10 : checkTwoVarTree true (196608) (819200) (65536) (32768) (622592) (638976) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨34,35⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_11 : checkTwoVarTree true (163840) (884736) (32768) (32768) (622592) (638976) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨34,35⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leaf ⟨20,35⟩ ⟨0,0⟩ ⟨140,24⟩ 2) (.leafQ3 4)))
private theorem c_12 : checkTwoVarTree true (229376) (884736) (32768) (32768) (622592) (638976) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (196608) (884736) (65536) (32768) (622592) (638976) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (196608) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY3 t_9 t_14
private theorem c_15 : checkTwoVarTree true (196608) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitX3 t_8 t_15
private theorem c_16 : checkTwoVarTree true (196608) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .splitX2 t_7 t_16
private theorem c_17 : checkTwoVarTree true (131072) (851968) (131072) (65536) (589824) (622592) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨-5,-53⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-8,-85⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨-34,149⟩ ⟨128,8⟩ ⟨0,0⟩ 5) (.leaf ⟨-15,114⟩ ⟨136,-12⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨3,122⟩ ⟨128,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,81⟩ ⟨120,-12⟩ ⟨0,0⟩ 3))))
private theorem c_18 : checkTwoVarTree true (65536) (983040) (65536) (65536) (557056) (622592) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leaf ⟨128,0⟩ ⟨-4,-53⟩ ⟨0,0⟩ 5) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_19 : checkTwoVarTree true (65536) (950272) (65536) (32768) (622592) (606208) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-13,-81⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-17,-76⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-28,-125⟩ ⟨0,0⟩ 5)))
private theorem c_20 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (622592) (606208) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (65536) (983040) (65536) (65536) (622592) (606208) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_22 : checkTwoVarTree true (65536) (950272) (65536) (32768) (622592) (638976) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_23 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (622592) (638976) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-29,139⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.leaf ⟨52,-6⟩ ⟨-19,-62⟩ ⟨0,0⟩ 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_24 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (622592) (638976) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (622592) (638976) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (65536) (983040) (65536) (65536) (622592) (638976) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (65536) (983040) (65536) (65536) (622592) (622592) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX3 t_18 t_27
private theorem c_28 : checkTwoVarTree true (65536) (983040) (65536) (65536) (589824) (622592) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_18 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-7,38⟩ ⟨28,4⟩ ⟨0,0⟩ 5) (.leaf ⟨-5,144⟩ ⟨128,4⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨66,-8⟩ ⟨-12,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨110,-16⟩ ⟨-18,-127⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨120,-16⟩ ⟨-11,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨116,-16⟩ ⟨-9,-156⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (196608) (950272) (65536) (32768) (557056) (622592) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-23,-126⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨3,65⟩ ⟨144,8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,45⟩ ⟨140,8⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (557056) (622592) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (622592) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨96,-12⟩ ⟨-7,-58⟩ ⟨0,0⟩ 7) (.leaf ⟨104,-16⟩ ⟨-13,-83⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨35,33⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (163840) (950272) (32768) (32768) (622592) (606208) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨116,-16⟩ ⟨-3,-102⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-84⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,-41⟩ ⟨0,0⟩ 7))) (.splitX2 (.leaf ⟨64,8⟩ ⟨1,-64⟩ ⟨0,0⟩ 6) (.leaf ⟨3,109⟩ ⟨128,-2⟩ ⟨0,0⟩ 4)))
private theorem c_33 : checkTwoVarTree true (229376) (950272) (32768) (32768) (622592) (606208) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (196608) (950272) (65536) (32768) (622592) (606208) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-9,67⟩ ⟨64,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,118⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨104,-10⟩ ⟨-17,-143⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 4))
private theorem c_35 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (622592) (606208) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (606208) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_37 : checkTwoVarTree true (163840) (950272) (32768) (32768) (622592) (638976) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨140,-6⟩ ⟨-7,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨17,112⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨108,-4⟩ ⟨-5,-144⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 3)))
private theorem c_38 : checkTwoVarTree true (229376) (950272) (32768) (32768) (606208) (638976) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_39 : checkTwoVarTree true (229376) (950272) (32768) (32768) (638976) (638976) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (229376) (950272) (32768) (32768) (622592) (638976) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (196608) (950272) (65536) (32768) (622592) (638976) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-17,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-14⟩ ⟨-38,-159⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 7)))
private theorem c_42 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (622592) (638976) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-5,78⟩ ⟨140,16⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.splitX2 (.leaf ⟨1,64⟩ ⟨124,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨5,55⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)))
private theorem c_43 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (622592) (638976) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (622592) (638976) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (638976) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY3 t_36 t_45
private theorem c_46 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (622592) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_36 c_45
private def t_47 : TwoVarTree := .splitX3 t_31 t_46
private theorem c_47 : checkTwoVarTree true (196608) (983040) (65536) (65536) (589824) (622592) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_31 c_46
private def t_48 : TwoVarTree := .splitX2 t_28 t_47
private theorem c_48 : checkTwoVarTree true (131072) (983040) (131072) (65536) (589824) (622592) (65536) (32768) t_48 = true := combine_splitX2 (by decide) c_28 c_47
private def t_49 : TwoVarTree := .splitY2 t_17 t_48
private theorem c_49 : checkTwoVarTree true (131072) (917504) (131072) (131072) (589824) (622592) (65536) (32768) t_49 = true := combine_splitY2 (by decide) c_17 c_48
private def t_50 : TwoVarTree := .splitY3 t_2 t_49
private theorem c_50 : checkTwoVarTree true (131072) (917504) (131072) (131072) (589824) (589824) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_2 c_49
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨37,48⟩ ⟨0,0⟩ ⟨160,16⟩ 3) (.leafQ3 4)))))
private theorem c_51 : checkTwoVarTree true (65536) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))))
private theorem c_52 : checkTwoVarTree true (65536) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (65536) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_54 : checkTwoVarTree true (196608) (851968) (65536) (65536) (688128) (540672) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨66,0⟩ ⟨0,0⟩ ⟨17,-23⟩ 1) (.leaf ⟨39,48⟩ ⟨0,0⟩ ⟨128,16⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨37,48⟩ ⟨0,0⟩ ⟨144,16⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨76,-103⟩ 2) (.splitY3 (.leaf ⟨39,37⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leafQ3 4)))))
private theorem c_55 : checkTwoVarTree true (196608) (851968) (65536) (65536) (688128) (573440) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (196608) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨116,-109⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨41,48⟩ ⟨0,0⟩ ⟨152,16⟩ 2) (.leafQ3 3)) (.splitX3 (.leaf ⟨41,46⟩ ⟨0,0⟩ ⟨138,16⟩ 2) (.leaf ⟨21,17⟩ ⟨0,0⟩ ⟨70,0⟩ 5))))
private theorem c_57 : checkTwoVarTree true (196608) (851968) (65536) (65536) (753664) (540672) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_58 : checkTwoVarTree true (196608) (851968) (65536) (65536) (753664) (573440) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (196608) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (196608) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitX2 t_53 t_60
private theorem c_61 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (557056) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_53 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨61,0⟩ ⟨-2,-15⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨77,-102⟩ 2)) (.splitX3 (.leaf ⟨100,0⟩ ⟨-1,-30⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-29⟩ ⟨0,0⟩ 3) (.leafQ3 3))))
private theorem c_62 : checkTwoVarTree true (65536) (950272) (65536) (32768) (688128) (540672) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨108,4⟩ ⟨-7,-50⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-11,-46⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨16,0⟩ ⟨-1,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨120,10⟩ ⟨-9,-76⟩ ⟨0,0⟩ 4)))
private theorem c_63 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (688128) (540672) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (540672) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (65536) (950272) (65536) (32768) (688128) (573440) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨118,4⟩ ⟨-9,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨52,2⟩ ⟨-5,-38⟩ ⟨0,0⟩ 2)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_66 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (688128) (573440) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (573440) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_69 : checkTwoVarTree true (65536) (950272) (65536) (32768) (753664) (540672) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_70 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (753664) (540672) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (540672) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_72 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (573440) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_68 t_73
private theorem c_74 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨128,0⟩ ⟨-2,-29⟩ ⟨0,0⟩ 2) (.leaf ⟨39,30⟩ ⟨0,0⟩ ⟨128,0⟩ 2))) (.splitY2 (.splitX3 (.leaf ⟨122,-12⟩ ⟨1,-59⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨2,-51⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨11,13⟩ ⟨7,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨124,0⟩ ⟨3,-81⟩ ⟨0,0⟩ 3))))
private theorem c_75 : checkTwoVarTree true (196608) (950272) (65536) (32768) (688128) (540672) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨142,0⟩ ⟨-8,-79⟩ ⟨0,0⟩ 3) (.leaf ⟨124,0⟩ ⟨-5,-79⟩ ⟨0,0⟩ 3)) (.leaf ⟨72,0⟩ ⟨-5,-58⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨106,-2⟩ ⟨-3,-78⟩ ⟨0,0⟩ 3) (.leaf ⟨138,2⟩ ⟨1,-119⟩ ⟨0,0⟩ 2)) (.leaf ⟨124,-4⟩ ⟨-1,-128⟩ ⟨0,0⟩ 3)))
private theorem c_76 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (688128) (540672) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (540672) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,-77⟩ 1) (.leaf ⟨37,32⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_78 : checkTwoVarTree true (163840) (950272) (32768) (32768) (688128) (573440) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨76,-103⟩ 1) (.leaf ⟨37,32⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨39,31⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_79 : checkTwoVarTree true (229376) (950272) (32768) (32768) (688128) (573440) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (196608) (950272) (65536) (32768) (688128) (573440) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-7,-78⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,65⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_81 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (688128) (573440) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨5,128⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨50,-2⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨-15,74⟩ ⟨64,10⟩ ⟨32,49⟩ 6) (.leaf ⟨5,117⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 5))))
private theorem c_82 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (688128) (573440) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (688128) (573440) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (573440) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitY3 t_77 t_84
private theorem c_85 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_77 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨41,29⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨41,30⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_86 : checkTwoVarTree true (196608) (950272) (65536) (32768) (753664) (540672) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_87 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (753664) (540672) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨2,77⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_88 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (753664) (540672) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (753664) (540672) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (540672) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_91 : checkTwoVarTree true (196608) (950272) (65536) (32768) (753664) (573440) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_92 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (753664) (573440) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (573440) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX3 t_85 t_94
private theorem c_95 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_85 c_94
private def t_96 : TwoVarTree := .splitX2 t_74 t_95
private theorem c_96 : checkTwoVarTree true (131072) (983040) (131072) (65536) (720896) (557056) (65536) (32768) t_96 = true := combine_splitX2 (by decide) c_74 c_95
private def t_97 : TwoVarTree := .splitY2 t_61 t_96
private theorem c_97 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (557056) (65536) (32768) t_97 = true := combine_splitY2 (by decide) c_61 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)))) .skip)
private theorem c_98 : checkTwoVarTree true (65536) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨37,33⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨37,33⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_99 : checkTwoVarTree true (196608) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_100 : checkTwoVarTree true (196608) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (196608) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 4) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))))
private theorem c_102 : checkTwoVarTree true (196608) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (196608) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_98 t_103
private theorem c_104 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (622592) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_98 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_105 : checkTwoVarTree true (65536) (950272) (65536) (32768) (688128) (606208) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_106 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (688128) (606208) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (606208) (32768) (16384) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 2))))
private theorem c_108 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (638976) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_110 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (606208) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_111 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (638976) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX3 t_109 t_112
private theorem c_113 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_109 c_112
private def t_114 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_114 : checkTwoVarTree true (163840) (950272) (32768) (32768) (688128) (606208) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_115 : checkTwoVarTree true (229376) (950272) (32768) (32768) (688128) (606208) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (196608) (950272) (65536) (32768) (688128) (606208) (32768) (16384) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 5)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_117 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (688128) (606208) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨106,2⟩ ⟨3,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,109⟩ ⟨156,-2⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leaf ⟨96,-16⟩ ⟨-25,-145⟩ ⟨54,-97⟩ 4)))
private theorem c_118 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (671744) (606208) (16384) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_119 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (704512) (606208) (16384) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (688128) (606208) (32768) (16384) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_117 t_120
private theorem c_121 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (688128) (606208) (32768) (16384) t_121 = true := combine_splitX2 (by decide) c_117 c_120
private def t_122 : TwoVarTree := .splitY2 t_116 t_121
private theorem c_122 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (606208) (32768) (16384) t_122 = true := combine_splitY2 (by decide) c_116 c_121
private def t_123 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_123 : checkTwoVarTree true (196608) (950272) (65536) (32768) (688128) (638976) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5))
private theorem c_124 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (688128) (638976) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_125 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (688128) (638976) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (688128) (638976) (32768) (16384) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_123 t_126
private theorem c_127 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (638976) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := .splitY3 t_122 t_127
private theorem c_128 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_128 = true := combine_splitY3 (by decide) c_122 c_127
private def t_129 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_129 : checkTwoVarTree true (196608) (950272) (65536) (32768) (753664) (606208) (32768) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_130 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (753664) (606208) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (606208) (32768) (16384) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 2))))
private theorem c_132 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (638976) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_133 = true := combine_splitY3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX3 t_128 t_133
private theorem c_134 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_134 = true := combine_splitX3 (by decide) c_128 c_133
private def t_135 : TwoVarTree := .splitX2 t_113 t_134
private theorem c_135 : checkTwoVarTree true (131072) (983040) (131072) (65536) (720896) (622592) (65536) (32768) t_135 = true := combine_splitX2 (by decide) c_113 c_134
private def t_136 : TwoVarTree := .splitY2 t_104 t_135
private theorem c_136 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (622592) (65536) (32768) t_136 = true := combine_splitY2 (by decide) c_104 c_135
private def t_137 : TwoVarTree := .splitY3 t_97 t_136
private theorem c_137 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (589824) (65536) (65536) t_137 = true := combine_splitY3 (by decide) c_97 c_136
private def t_138 : TwoVarTree := .splitX3 t_50 t_137
private theorem c_138 : checkTwoVarTree true (131072) (917504) (131072) (131072) (655360) (589824) (131072) (65536) t_138 = true := combine_splitX3 (by decide) c_50 c_137

def s3_tree_372 : TwoVarTree := t_138
theorem s3_cert_372 : checkTwoVarTree true (131072) (917504) (131072) (131072) (655360) (589824) (131072) (65536) s3_tree_372 = true := c_138

end DualSmale
