import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-753664) (557056) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-6⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2)))) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨186,48⟩ ⟨4,-5⟩ 4) (.leaf ⟨1,2⟩ ⟨120,0⟩ ⟨1,-3⟩ 6))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,8⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨144,-6⟩ ⟨1,-3⟩ 3))) .skip)))))
private theorem c_1 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨168,60⟩ ⟨3,-6⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨172,32⟩ ⟨1,-7⟩ 3) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨84,68⟩ ⟨2,-1⟩ 3)))) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_2 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-753664) (540672) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨2,9⟩ ⟨176,0⟩ ⟨0,-2⟩ 4)) (.leaf ⟨2,5⟩ ⟨218,-10⟩ ⟨1,-3⟩ 2)) (.leaf ⟨2,4⟩ ⟨162,6⟩ ⟨-1,-13⟩ 2))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨2,3⟩ ⟨218,8⟩ ⟨2,-4⟩ 2) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨184,-24⟩ ⟨0,-5⟩ 2)))))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,36⟩ ⟨1,-3⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨200,36⟩ ⟨2,-3⟩ 4)))))))
private theorem c_3 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-753664) (573440) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-753664) (557056) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-753664) (557056) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨218,68⟩ ⟨2,-3⟩ 5))))))
private theorem c_7 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-688128) (557056) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-720896) (557056) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-753664) (622592) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨194,-12⟩ ⟨2,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨164,-32⟩ ⟨0,-7⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨194,-22⟩ ⟨2,-7⟩ 5)))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨170,56⟩ ⟨3,-3⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨166,56⟩ ⟨3,-3⟩ 3)))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_11 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-688128) (606208) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨188,-16⟩ ⟨0,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨178,-32⟩ ⟨0,-7⟩ 7))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨168,-32⟩ ⟨1,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨3,-7⟩ 4))))))
private theorem c_12 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-688128) (638976) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-704512) (606208) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨218,4⟩ ⟨3,-6⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨218,2⟩ ⟨4,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨198,84⟩ ⟨4,-3⟩ 2)) (.splitY2 (.leaf ⟨1,1⟩ ⟨178,-32⟩ ⟨-1,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨4,-3⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨180,72⟩ ⟨4,-3⟩ 3))))
private theorem c_15 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-704512) (606208) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,5⟩ ⟨218,36⟩ ⟨3,-4⟩ 4) (.splitY2 .skip (.leaf ⟨12,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨130,-42⟩ ⟨-1,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨3,-3⟩ 3)))
private theorem c_16 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-704512) (606208) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-704512) (606208) (16384) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-704512) (606208) (16384) (16384) t_18 = true := combine_splitY2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_19 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-671744) (606208) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-688128) (606208) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-704512) (638976) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-671744) (638976) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨2,9⟩ ⟨194,42⟩ ⟨6,-5⟩ 2) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,5⟩ ⟨112,0⟩ ⟨1,-2⟩ 3)))) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨194,4⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨218,86⟩ ⟨5,-6⟩ 2)) (.splitY2 (.leaf ⟨1,1⟩ ⟨186,-32⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,5⟩ ⟨152,72⟩ ⟨5,-3⟩ 2))))
private theorem c_23 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-671744) (638976) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨186,-16⟩ ⟨-1,-3⟩ 6)) (.leaf ⟨0,2⟩ ⟨85,14⟩ ⟨1,-2⟩ 6)) .skip) (.leaf ⟨1,1⟩ ⟨168,62⟩ ⟨3,-3⟩ 4))
private theorem c_24 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-671744) (638976) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-671744) (638976) (16384) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-671744) (638976) (16384) (16384) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-688128) (638976) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitX2 t_13 t_28
private theorem c_29 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-688128) (622592) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_13 c_28
private def t_30 : TwoVarTree := .splitY2 t_10 t_29
private theorem c_30 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-688128) (622592) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_10 c_29
private def t_31 : TwoVarTree := .splitX3 t_9 t_30
private theorem c_31 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-720896) (622592) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_9 c_30
private def t_32 : TwoVarTree := .splitY3 t_8 t_31
private theorem c_32 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_8 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_33 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-753664) (557056) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨146,78⟩ ⟨1,-6⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨156,76⟩ ⟨6,-13⟩ 5) (.leaf ⟨0,1⟩ ⟨156,72⟩ ⟨5,-13⟩ 4))))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,44⟩ ⟨0,-5⟩ 2)) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨9,30⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨-2,5⟩ ⟨138,82⟩ ⟨1,-3⟩ 5))))
private theorem c_34 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-770048) (540672) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-27⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,76⟩ ⟨1,-2⟩ 4) (.leaf ⟨-2,5⟩ ⟨202,68⟩ ⟨1,-2⟩ 4))))
private theorem c_35 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-737280) (540672) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-753664) (540672) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨154,68⟩ ⟨1,-2⟩ 2)))) .skip)))
private theorem c_37 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-770048) (573440) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-737280) (573440) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨14,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨17,36⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨182,36⟩ ⟨1,-6⟩ 3) (.leaf ⟨2,1⟩ ⟨174,86⟩ ⟨3,-5⟩ 2)) (.leaf ⟨0,3⟩ ⟨162,70⟩ ⟨2,-9⟩ 3)))
private theorem c_39 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-737280) (573440) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨192,76⟩ ⟨3,-6⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨19,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨168,60⟩ ⟨1,-4⟩ 3))) (.leaf ⟨1,1⟩ ⟨196,76⟩ ⟨2,-3⟩ 7))
private theorem c_40 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-737280) (573440) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-737280) (573440) (16384) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-737280) (573440) (16384) (16384) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-753664) (573440) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY3 t_36 t_43
private theorem c_44 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-50⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-85⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,63⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨18,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨3,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_45 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-753664) (540672) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨100,70⟩ ⟨1,-3⟩ 3) .skip)) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨-2,5⟩ ⟨162,70⟩ ⟨1,-3⟩ 2)) (.leaf ⟨-4,7⟩ ⟨162,74⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨136,50⟩ ⟨0,-11⟩ 3)))) (.leaf ⟨0,3⟩ ⟨218,36⟩ ⟨0,-3⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨154,72⟩ ⟨1,-5⟩ 2) (.leaf ⟨0,1⟩ ⟨158,70⟩ ⟨1,-11⟩ 4)) (.leaf ⟨0,1⟩ ⟨202,80⟩ ⟨0,-4⟩ 3)))
private theorem c_46 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-753664) (540672) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-11⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨114,52⟩ ⟨0,-5⟩ 5) (.leaf ⟨-2,7⟩ ⟨218,56⟩ ⟨0,-3⟩ 2)) (.leaf ⟨0,3⟩ ⟨74,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨9,30⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,2⟩ ⟨216,62⟩ ⟨-1,-5⟩ 6))
private theorem c_47 : checkTwoVarTree true (245760) (892928) (16384) (8192) (-753664) (540672) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨184,72⟩ ⟨0,-11⟩ 3) (.leaf ⟨0,1⟩ ⟨150,64⟩ ⟨0,-11⟩ 5)) (.leaf ⟨-4,9⟩ ⟨218,58⟩ ⟨0,-3⟩ 2)) (.leaf ⟨2,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-3⟩ 2))
private theorem c_48 : checkTwoVarTree true (245760) (909312) (16384) (8192) (-753664) (540672) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-753664) (540672) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-753664) (540672) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitY2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-753664) (540672) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨156,72⟩ ⟨1,-12⟩ 3) (.leaf ⟨9,20⟩ ⟨152,-56⟩ ⟨0,-1⟩ 2)))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨2,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨84,-8⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨148,64⟩ ⟨0,-11⟩ 3) (.leaf ⟨0,1⟩ ⟨128,40⟩ ⟨-1,-11⟩ 3))) (.splitY2 (.leaf ⟨11,20⟩ ⟨136,-68⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,20⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))))
private theorem c_52 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-770048) (573440) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨-3,-24⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨-8,-79⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨19,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨19,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_53 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-737280) (573440) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨218,26⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,3⟩ ⟨218,32⟩ ⟨0,-4⟩ 4)) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨158,58⟩ ⟨-1,-12⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨166,50⟩ ⟨-2,-13⟩ 2))) (.leaf ⟨0,1⟩ ⟨122,48⟩ ⟨-1,-6⟩ 5)) (.leaf ⟨3,39⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-737280) (573440) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-737280) (573440) (16384) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-753664) (573440) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY3 t_51 t_56
private theorem c_57 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitX2 t_44 t_57
private theorem c_58 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-753664) (557056) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_44 c_57
private def t_59 : TwoVarTree := .splitY2 t_33 t_58
private theorem c_59 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-753664) (557056) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_33 c_58
private def t_60 : TwoVarTree := (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_60 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-688128) (557056) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-27⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨0,-3⟩ 7)) (.splitY3 (.leaf ⟨0,1⟩ ⟨148,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨154,8⟩ ⟨1,-2⟩ 2)))))
private theorem c_61 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-688128) (557056) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-51⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_62 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-688128) (557056) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-2,5⟩ ⟨206,60⟩ ⟨1,-3⟩ 3) (.leaf ⟨-2,5⟩ ⟨214,68⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,1⟩ ⟨216,84⟩ ⟨1,-2⟩ 2))) (.leaf ⟨-1,4⟩ ⟨146,0⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,9⟩ ⟨138,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨0,-1⟩ 3)))
private theorem c_63 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-688128) (557056) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-688128) (557056) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-688128) (557056) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-688128) (557056) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitX3 t_59 t_66
private theorem c_67 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-720896) (557056) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,10⟩ ⟨186,0⟩ ⟨2,-2⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,11⟩ ⟨128,6⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨210,70⟩ ⟨1,-4⟩ 3)))) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨166,66⟩ ⟨1,-3⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨170,66⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨80,-26⟩ ⟨0,-1⟩ 5) .skip) (.leaf ⟨-1,3⟩ ⟨109,34⟩ ⟨0,-2⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨218,72⟩ ⟨0,-5⟩ 2)))) .skip)))))))
private theorem c_68 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-753664) (622592) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-6,-53⟩ ⟨0,0⟩ 2))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_69 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-29⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨19,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_70 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-688128) (606208) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨158,2⟩ ⟨1,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-13⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨170,38⟩ ⟨0,-5⟩ 4))) (.leaf ⟨128,0⟩ ⟨-7,-27⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨154,22⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨0,17⟩ ⟨138,16⟩ ⟨2,-1⟩ 6) (.leaf ⟨0,3⟩ ⟨202,28⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,3⟩ ⟨212,56⟩ ⟨1,-3⟩ 2)))
private theorem c_71 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-688128) (606208) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,30⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,5⟩ ⟨202,18⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨154,10⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,38⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨186,28⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,4⟩ ⟨186,-16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,8⟩ ⟨190,-28⟩ ⟨1,-2⟩ 4)))
private theorem c_72 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-688128) (606208) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-688128) (606208) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-688128) (606208) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨218,36⟩ ⟨2,-5⟩ 3) (.leaf ⟨2,4⟩ ⟨86,-18⟩ ⟨-1,-4⟩ 2)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨218,24⟩ ⟨2,-3⟩ 4))) .skip)))
private theorem c_75 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-704512) (638976) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨21,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_76 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-671744) (638976) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨78,52⟩ ⟨1,-2⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-6,-27⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨0,3⟩ ⟨200,26⟩ ⟨1,-3⟩ 3) (.splitX3 .skip (.leaf ⟨5,14⟩ ⟨144,-36⟩ ⟨1,-2⟩ 3))))) (.splitX2 (.leaf ⟨0,3⟩ ⟨202,22⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,3⟩ ⟨154,26⟩ ⟨2,-3⟩ 2)))
private theorem c_77 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-671744) (638976) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨212,-74⟩ ⟨-1,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-26⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨2,3⟩ ⟨218,-42⟩ ⟨1,-4⟩ 3))
private theorem c_78 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-671744) (638976) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-671744) (638976) (16384) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-671744) (638976) (16384) (16384) t_80 = true := combine_splitY2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitX3 t_75 t_80
private theorem c_81 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-688128) (638976) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitY3 t_74 t_81
private theorem c_82 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_74 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-26⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-48⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨-1,-7⟩ 4)) .skip))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-51⟩ ⟨0,0⟩ 2) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-10,-87⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-9,-84⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-10,-87⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-9⟩ 5)))))
private theorem c_83 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-688128) (606208) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,63⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨3,50⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_84 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-688128) (606208) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-688128) (606208) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,3⟩ ⟨160,48⟩ ⟨0,-7⟩ 3) (.leaf ⟨1,3⟩ ⟨154,16⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,3⟩ ⟨154,16⟩ ⟨1,-3⟩ 2)) (.splitY2 (.leaf ⟨1,4⟩ ⟨96,-16⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨1,-2⟩ 5)))
private theorem c_86 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-688128) (606208) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-688128) (606208) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨218,30⟩ ⟨0,-5⟩ 2)) (.leaf ⟨-4,10⟩ ⟨170,56⟩ ⟨3,-1⟩ 7)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-2,6⟩ ⟨218,58⟩ ⟨3,-2⟩ 4)))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨72,-8⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨154,46⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨-1,3⟩ ⟨154,46⟩ ⟨1,-2⟩ 3))) (.leaf ⟨-1,5⟩ ⟨218,36⟩ ⟨1,-4⟩ 4))))
private theorem c_88 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-704512) (638976) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-49⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-10⟩ 4) (.leaf ⟨128,0⟩ ⟨-9,-84⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.leaf ⟨-1,4⟩ ⟨106,32⟩ ⟨1,-1⟩ 2)))) .skip)) (.splitY2 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨2,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3))))
private theorem c_89 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-671744) (638976) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,20⟩ ⟨206,-2⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,2⟩ ⟨218,34⟩ ⟨0,-3⟩ 4)) (.splitY2 (.leaf ⟨-1,10⟩ ⟨198,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨216,76⟩ ⟨1,-3⟩ 3)))
private theorem c_90 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-671744) (638976) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-671744) (638976) (16384) (16384) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-688128) (638976) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := .splitY3 t_87 t_92
private theorem c_93 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_87 c_92
private def t_94 : TwoVarTree := .splitX2 t_82 t_93
private theorem c_94 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-688128) (622592) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_82 c_93
private def t_95 : TwoVarTree := .splitY2 t_69 t_94
private theorem c_95 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-688128) (622592) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_69 c_94
private def t_96 : TwoVarTree := .splitX3 t_68 t_95
private theorem c_96 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-720896) (622592) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_68 c_95
private def t_97 : TwoVarTree := .splitY3 t_67 t_96
private theorem c_97 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_67 c_96
private def t_98 : TwoVarTree := .splitX2 t_32 t_97
private theorem c_98 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-720896) (589824) (65536) (65536) t_98 = true := combine_splitX2 (by decide) c_32 c_97

def s3_tree_243 : TwoVarTree := t_98
theorem s3_cert_243 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-720896) (589824) (65536) (65536) s3_tree_243 = true := c_98

end DualSmale
