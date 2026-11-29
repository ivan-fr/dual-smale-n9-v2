import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨218,78⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨216,86⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨176,16⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨208,84⟩ ⟨0,-1⟩ 2)))
private theorem c_0 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨8,21⟩ ⟨164,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨-2,3⟩ ⟨126,70⟩ ⟨1,-1⟩ 2)) (.leaf ⟨0,1⟩ ⟨194,68⟩ ⟨1,-2⟩ 3)) (.splitX3 (.leaf ⟨0,3⟩ ⟨216,70⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨214,86⟩ ⟨1,-1⟩ 2)))
private theorem c_1 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-753664) (606208) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨218,78⟩ ⟨2,-3⟩ 3))) .skip) (.leaf ⟨-1,3⟩ ⟨154,56⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨144,68⟩ ⟨1,-11⟩ 3) .skip) (.splitY3 (.leaf ⟨0,3⟩ ⟨162,64⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨182,2⟩ ⟨-6,-21⟩ 5))) (.leaf ⟨0,1⟩ ⟨152,76⟩ ⟨2,-11⟩ 4)) (.leaf ⟨0,4⟩ ⟨170,26⟩ ⟨2,-1⟩ 2)))
private theorem c_2 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-753664) (638976) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-753664) (622592) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,7⟩ ⟨128,-28⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitY3 (.leaf ⟨0,7⟩ ⟨112,-30⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨108,-50⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨0,1⟩ ⟨93,7⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,3⟩ ⟨186,28⟩ ⟨0,-3⟩ 3))
private theorem c_4 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-753664) (622592) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-753664) (622592) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨210,82⟩ ⟨0,-2⟩ 4) (.leaf ⟨-1,2⟩ ⟨218,48⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨154,32⟩ ⟨0,-1⟩ 4))
private theorem c_6 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-720896) (622592) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_9 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,1⟩ ⟨202,74⟩ ⟨2,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨218,80⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨174,-14⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨208,-16⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2)))
private theorem c_10 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-720896) (622592) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨124,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨192,48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,48⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,3⟩ ⟨71,10⟩ ⟨0,0⟩ 5))
private theorem c_13 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨194,72⟩ ⟨0,-3⟩ 5) (.splitX3 (.leaf ⟨3,7⟩ ⟨128,-52⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨208,76⟩ ⟨-1,-4⟩ 4))) (.leaf ⟨1,4⟩ ⟨148,-36⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,25⟩ ⟨144,4⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨154,58⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨154,-48⟩ ⟨0,-1⟩ 3)))
private theorem c_14 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-753664) (622592) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨192,56⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3))
private theorem c_15 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-720896) (622592) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,24⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨154,84⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 4)))
private theorem c_18 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨208,-56⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_21 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-3,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_22 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (589824) (131072) (65536) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨186,30⟩ ⟨1,-2⟩ 2))) .skip)) (.splitX2 (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-4,9⟩ ⟨186,38⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,3⟩ ⟨218,40⟩ ⟨1,-4⟩ 2)) (.leaf ⟨0,1⟩ ⟨126,62⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨-2,5⟩ ⟨170,44⟩ ⟨1,-3⟩ 5))) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,40⟩ ⟨0,-4⟩ 4) (.splitX2 (.leaf ⟨0,1⟩ ⟨152,56⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨160,36⟩ ⟨-1,-5⟩ 3)))))
private theorem c_25 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-753664) (671744) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨160,50⟩ ⟨0,-13⟩ 5) (.leaf ⟨0,1⟩ ⟨176,54⟩ ⟨-1,-13⟩ 4))) .skip)))
private theorem c_26 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-753664) (704512) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-753664) (688128) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨218,68⟩ ⟨0,-3⟩ 5) (.splitX3 (.splitY3 (.leaf ⟨-2,11⟩ ⟨138,4⟩ ⟨1,-1⟩ 6) .skip) (.leaf ⟨2,3⟩ ⟨218,-32⟩ ⟨1,-4⟩ 2))) (.splitY3 (.leaf ⟨0,1⟩ ⟨216,76⟩ ⟨0,-3⟩ 5) (.leaf ⟨-1,3⟩ ⟨154,32⟩ ⟨1,-2⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨198,84⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨218,86⟩ ⟨1,-4⟩ 3)) (.leaf ⟨1,6⟩ ⟨218,-2⟩ ⟨2,-3⟩ 3)))
private theorem c_28 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,3⟩ ⟨206,2⟩ ⟨-1,-4⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨198,-34⟩ ⟨-1,-3⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨150,-6⟩ ⟨1,-3⟩ 2))) (.leaf ⟨0,1⟩ ⟨150,68⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨2,1⟩ ⟨218,-74⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,3⟩ ⟨218,-6⟩ ⟨1,-4⟩ 3)))) (.leaf ⟨1,2⟩ ⟨218,-26⟩ ⟨1,-2⟩ 4))
private theorem c_30 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨186,66⟩ ⟨0,-4⟩ 3) (.splitX3 (.leaf ⟨-1,10⟩ ⟨174,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,12⟩ ⟨176,-32⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,4⟩ ⟨148,-24⟩ ⟨1,-1⟩ 4))
private theorem c_31 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-753664) (688128) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨212,-40⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨93,-10⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨0,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,-16⟩ ⟨1,-2⟩ 3))
private theorem c_33 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-688128) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-720896) (688128) (65536) (32768) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,-18⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨-1,4⟩ ⟨218,28⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨156,64⟩ ⟨1,-2⟩ 4))))) .skip)
private theorem c_36 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-753664) (753664) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨218,2⟩ ⟨0,-3⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,5⟩ ⟨218,52⟩ ⟨3,-3⟩ 5) .skip) (.leaf ⟨-2,6⟩ ⟨218,16⟩ ⟨3,-3⟩ 8)) (.splitY2 (.leaf ⟨0,3⟩ ⟨218,28⟩ ⟨2,-3⟩ 4) (.leaf ⟨-1,4⟩ ⟨214,20⟩ ⟨1,-2⟩ 3))))
private theorem c_37 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-688128) (737280) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨154,-22⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨-1,3⟩ ⟨218,54⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨132,-4⟩ ⟨0,-9⟩ 6))) (.leaf ⟨0,2⟩ ⟨170,2⟩ ⟨1,-2⟩ 7))
private theorem c_38 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-688128) (737280) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-688128) (737280) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,-24⟩ ⟨1,-3⟩ 4)) (.splitY2 (.leaf ⟨2,1⟩ ⟨134,-18⟩ ⟨0,-7⟩ 2) (.leaf ⟨-1,3⟩ ⟨154,-12⟩ ⟨1,-2⟩ 5)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨-2,5⟩ ⟨218,36⟩ ⟨3,-3⟩ 8)) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨146,-48⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨210,-54⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨-1,3⟩ ⟨154,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨-2,4⟩ ⟨186,10⟩ ⟨1,-2⟩ 3)))))
private theorem c_40 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-688128) (770048) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-688128) (753664) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-720896) (753664) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitY3 t_35 t_42
private theorem c_43 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_35 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-1,5⟩ ⟨96,-6⟩ ⟨0,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨126,56⟩ ⟨1,-4⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨136,56⟩ ⟨-1,-6⟩ 6) (.leaf ⟨0,1⟩ ⟨150,76⟩ ⟨1,-4⟩ 2)))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨112,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨160,48⟩ ⟨-1,-12⟩ 3)) (.leaf ⟨2,11⟩ ⟨156,-44⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,64⟩ ⟨1,-2⟩ 2)))
private theorem c_44 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-753664) (671744) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨109,38⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨-1,3⟩ ⟨218,72⟩ ⟨0,-4⟩ 3)))
private theorem c_45 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-753664) (704512) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-753664) (688128) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨218,58⟩ ⟨2,-1⟩ 7) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,70⟩ ⟨2,-3⟩ 4))) (.leaf ⟨-1,2⟩ ⟨154,74⟩ ⟨1,-1⟩ 4))
private theorem c_47 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-753664) (688128) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-753664) (688128) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,56⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,2⟩ ⟨178,-4⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,76⟩ ⟨1,-2⟩ 2)) (.splitY2 (.leaf ⟨2,4⟩ ⟨218,-14⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨0,-3⟩ 3)))
private theorem c_49 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨98,6⟩ ⟨1,-2⟩ 2)))
private theorem c_51 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-753664) (753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨0,3⟩ ⟨154,54⟩ ⟨2,-1⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨130,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-1,4⟩ ⟨218,32⟩ ⟨2,-3⟩ 3)) (.splitX3 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨218,2⟩ ⟨0,-3⟩ 6) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,-28⟩ ⟨0,-4⟩ 3)))))) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨218,44⟩ ⟨0,-4⟩ 3) (.splitX3 .skip (.leaf ⟨-2,5⟩ ⟨218,38⟩ ⟨1,-2⟩ 5))) (.leaf ⟨0,2⟩ ⟨218,36⟩ ⟨0,-3⟩ 8)))
private theorem c_52 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-688128) (753664) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨180,32⟩ ⟨0,-3⟩ 3) (.splitY2 (.leaf ⟨1,2⟩ ⟨144,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,2⟩ ⟨214,84⟩ ⟨1,-1⟩ 2))) (.splitX2 (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨212,16⟩ ⟨0,-1⟩ 3)))
private theorem c_55 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨218,-56⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨0,4⟩ ⟨218,-72⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨218,-72⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,2⟩ ⟨218,-72⟩ ⟨1,-2⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨214,-72⟩ ⟨-1,-2⟩ 4) (.leaf ⟨-1,2⟩ ⟨218,64⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,68⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨214,32⟩ ⟨0,-2⟩ 3))))
private theorem c_56 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-720896) (753664) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_58 = true := combine_splitY2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitX2 t_43 t_58
private theorem c_59 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_59 = true := combine_splitX2 (by decide) c_43 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨154,14⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨168,-12⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-68⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨136,-80⟩ ⟨0,-1⟩ 2)))
private theorem c_60 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨218,36⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,4⟩ ⟨88,2⟩ ⟨1,-1⟩ 2)) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-2,6⟩ ⟨206,16⟩ ⟨3,-3⟩ 3)) .skip) (.leaf ⟨-2,6⟩ ⟨218,24⟩ ⟨3,-5⟩ 3))) (.splitY3 (.leaf ⟨1,3⟩ ⟨154,-36⟩ ⟨1,-3⟩ 3) (.splitX3 (.leaf ⟨-3,6⟩ ⟨206,44⟩ ⟨4,-3⟩ 6) (.leaf ⟨0,2⟩ ⟨154,-20⟩ ⟨1,-3⟩ 3))))
private theorem c_61 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨216,48⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨-1,4⟩ ⟨202,40⟩ ⟨3,-4⟩ 3) (.leaf ⟨0,2⟩ ⟨214,32⟩ ⟨1,-3⟩ 3))) (.leaf ⟨0,2⟩ ⟨218,10⟩ ⟨1,-3⟩ 7))
private theorem c_62 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-622592) (753664) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-622592) (753664) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨218,-16⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,12⟩ ⟨134,-16⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨204,-20⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨0,-1⟩ 3)))
private theorem c_64 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-557056) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-2,3⟩ ⟨212,72⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨154,0⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨218,20⟩ ⟨2,-3⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-72⟩ ⟨0,-1⟩ 3))))
private theorem c_67 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨200,56⟩ ⟨0,0⟩ 4))
private theorem c_69 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-589824) (688128) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨154,16⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,3⟩ ⟨218,-36⟩ ⟨1,-3⟩ 5)) (.leaf ⟨0,1⟩ ⟨108,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,32⟩ ⟨0,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨108,-32⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,-56⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-1⟩ 3)))
private theorem c_70 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-589824) (753664) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,32⟩ ⟨1,-2⟩ 3) (.leaf ⟨-4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_72 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_68 t_73
private theorem c_74 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_74 = true := combine_splitX2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := .splitX3 t_59 t_74
private theorem c_75 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (720896) (131072) (65536) t_75 = true := combine_splitX3 (by decide) c_59 c_74
private def t_76 : TwoVarTree := .splitY3 t_24 t_75
private theorem c_76 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (655360) (131072) (131072) t_76 = true := combine_splitY3 (by decide) c_24 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨68,-8⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨200,24⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_77 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_78 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-720896) (589824) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_80 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-589824) (589824) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (589824) (131072) (65536) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨90,2⟩ ⟨1,-2⟩ 2) (.leaf ⟨-2,7⟩ ⟨218,-38⟩ ⟨1,-1⟩ 6)) (.splitY2 (.leaf ⟨1,2⟩ ⟨190,-34⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨154,72⟩ ⟨1,-2⟩ 2))) (.splitX2 (.leaf ⟨0,1⟩ ⟨204,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-48⟩ ⟨0,-1⟩ 3)))
private theorem c_82 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨168,78⟩ ⟨3,-4⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨212,76⟩ ⟨3,-2⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨154,44⟩ ⟨1,-2⟩ 3) (.leaf ⟨-1,5⟩ ⟨218,-84⟩ ⟨1,-1⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨214,-74⟩ ⟨0,-3⟩ 4) (.splitY2 (.leaf ⟨-1,8⟩ ⟨196,-36⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨214,16⟩ ⟨1,-1⟩ 2))))
private theorem c_83 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .skip
private theorem c_85 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,56⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨1,-2⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨214,-56⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨154,-48⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-84⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨212,-48⟩ ⟨0,-1⟩ 3)))) .skip)
private theorem c_87 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-720896) (720896) (65536) (65536) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨212,4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨1,-2⟩ 8) (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨150,-4⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_89 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨148,84⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨212,56⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_90 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-589824) (720896) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-589824) (720896) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (720896) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := .splitY3 t_81 t_92
private theorem c_93 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (655360) (131072) (131072) t_93 = true := combine_splitY3 (by decide) c_81 c_92
private def t_94 : TwoVarTree := .splitY2 t_76 t_93
private theorem c_94 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-655360) (655360) (131072) (131072) t_94 = true := combine_splitY2 (by decide) c_76 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,7⟩ ⟨148,32⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨218,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 5)))
private theorem c_95 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-720896) (589824) (65536) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨-2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_96 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-720896) (589824) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,80⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_98 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-720896) (589824) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_100 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-655360) (589824) (131072) (65536) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨186,10⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨216,84⟩ ⟨1,-3⟩ 4)) (.leaf ⟨-1,2⟩ ⟨210,82⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨3,4⟩ ⟨168,-68⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨218,76⟩ ⟨0,-3⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨218,48⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨212,72⟩ ⟨0,-1⟩ 3)))
private theorem c_102 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨208,76⟩ ⟨1,-4⟩ 5) .skip) (.leaf ⟨2,1⟩ ⟨210,-54⟩ ⟨0,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨178,8⟩ ⟨0,-2⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,64⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨154,-64⟩ ⟨-1,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨214,-64⟩ ⟨-1,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨178,28⟩ ⟨0,-2⟩ 4)))
private theorem c_103 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨214,84⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨34,1⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨212,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨212,-84⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,48⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨154,32⟩ ⟨0,-1⟩ 2))))
private theorem c_105 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,72⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨212,48⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨0,-1⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨218,16⟩ ⟨2,-3⟩ 2) (.leaf ⟨1,1⟩ ⟨212,72⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨1,3⟩ ⟨218,84⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨212,0⟩ ⟨0,-1⟩ 2)))) .skip)
private theorem c_107 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨218,48⟩ ⟨1,-2⟩ 3) (.splitY2 (.leaf ⟨0,2⟩ ⟨212,72⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_109 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-589824) (720896) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨212,84⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,1⟩ ⟨212,72⟩ ⟨0,0⟩ 2)))
private theorem c_110 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-589824) (720896) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨212,-76⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_112 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-589824) (720896) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-589824) (720896) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX3 t_108 t_113
private theorem c_114 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-655360) (720896) (131072) (65536) t_114 = true := combine_splitX3 (by decide) c_108 c_113
private def t_115 : TwoVarTree := .splitY3 t_101 t_114
private theorem c_115 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-655360) (655360) (131072) (131072) t_115 = true := combine_splitY3 (by decide) c_101 c_114
private def t_116 : TwoVarTree := .skip
private theorem c_116 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-655360) (655360) (131072) (131072) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-655360) (655360) (131072) (131072) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitX2 t_94 t_117
private theorem c_118 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-655360) (655360) (131072) (131072) t_118 = true := combine_splitX2 (by decide) c_94 c_117

def s3_tree_255 : TwoVarTree := t_118
theorem s3_cert_255 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-655360) (655360) (131072) (131072) s3_tree_255 = true := c_118

end DualSmale
