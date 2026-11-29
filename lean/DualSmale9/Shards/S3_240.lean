import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-3,24⟩ ⟨140,-6⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,24⟩ ⟨138,-8⟩ ⟨0,0⟩ 4)))))
private theorem c_0 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-901120) (540672) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨120,-34⟩ ⟨0,-1⟩ 3)))) .skip))
private theorem c_1 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-868352) (540672) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨104,-58⟩ ⟨0,-1⟩ 2)) (.splitY2 (.leaf ⟨1,1⟩ ⟨192,40⟩ ⟨0,-8⟩ 8) (.leaf ⟨-4,23⟩ ⟨186,4⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-9⟩ 8))))) (.splitX2 (.splitY2 (.leaf ⟨-2,3⟩ ⟨142,64⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨168,64⟩ ⟨1,-10⟩ 3)) (.leaf ⟨1,4⟩ ⟨132,-72⟩ ⟨0,-1⟩ 2)))
private theorem c_2 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-868352) (540672) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,4⟩ ⟨112,-12⟩ ⟨0,-1⟩ 2)) .skip) (.splitY3 (.leaf ⟨-2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,7⟩ ⟨106,-4⟩ ⟨0,-1⟩ 5))) (.leaf ⟨0,3⟩ ⟨110,-40⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,12⟩ ⟨70,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,6⟩ ⟨158,-68⟩ ⟨0,-1⟩ 2)))
private theorem c_3 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-868352) (540672) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-868352) (540672) (16384) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-868352) (540672) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-884736) (540672) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-1,9⟩ ⟨148,-22⟩ ⟨0,-1⟩ 5) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,4⟩ ⟨132,-64⟩ ⟨0,-1⟩ 2)) .skip) (.leaf ⟨-1,10⟩ ⟨164,-36⟩ ⟨0,-1⟩ 5)))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨108,-40⟩ ⟨0,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨-1,12⟩ ⟨70,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,10⟩ ⟨178,-62⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,12⟩ ⟨176,-72⟩ ⟨0,-1⟩ 4))))))
private theorem c_7 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-884736) (573440) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-884736) (557056) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨7,21⟩ ⟨156,-76⟩ ⟨0,-1⟩ 4)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨176,32⟩ ⟨-1,-9⟩ 5)))) .skip) (.splitX2 (.leaf ⟨8,21⟩ ⟨172,-84⟩ ⟨0,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨200,48⟩ ⟨-1,-9⟩ 5) (.leaf ⟨0,1⟩ ⟨174,34⟩ ⟨-1,-9⟩ 4)) (.leaf ⟨-2,21⟩ ⟨80,-2⟩ ⟨0,0⟩ 4))))
private theorem c_9 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-819200) (540672) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨188,48⟩ ⟨0,-8⟩ 8) (.leaf ⟨1,5⟩ ⟨116,-56⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨164,42⟩ ⟨0,-9⟩ 7) (.leaf ⟨-1,5⟩ ⟨116,-4⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨176,36⟩ ⟨-1,-9⟩ 4))) (.leaf ⟨-3,23⟩ ⟨128,0⟩ ⟨0,0⟩ 8))) (.leaf ⟨1,12⟩ ⟨58,-4⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-819200) (540672) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-819200) (540672) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨-1,-8⟩ 5)) .skip) (.splitY3 (.leaf ⟨-1,20⟩ ⟨68,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨164,24⟩ ⟨-1,-9⟩ 5)))) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨156,76⟩ ⟨3,-8⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,56⟩ ⟨1,-4⟩ 3))) (.leaf ⟨1,40⟩ ⟨140,-4⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,21⟩ ⟨80,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,3⟩ ⟨120,-32⟩ ⟨0,-1⟩ 4))
private theorem c_12 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-819200) (540672) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-819200) (540672) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-3,7⟩ ⟨106,10⟩ ⟨0,-1⟩ 4))))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨112,-28⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨176,56⟩ ⟨3,-9⟩ 6)))))
private theorem c_14 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-835584) (573440) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨198,36⟩ ⟨-1,-9⟩ 3) (.leaf ⟨8,21⟩ ⟨172,-80⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨8,21⟩ ⟨172,-74⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨160,78⟩ ⟨3,-9⟩ 3) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨192,72⟩ ⟨3,-9⟩ 3) (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨218,62⟩ ⟨1,-2⟩ 2)))))
private theorem c_15 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-802816) (573440) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.leaf ⟨2,7⟩ ⟨128,-56⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨188,84⟩ ⟨3,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨154,44⟩ ⟨-1,-5⟩ 3)))
private theorem c_16 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-802816) (573440) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-802816) (573440) (16384) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.leaf ⟨0,3⟩ ⟨218,58⟩ ⟨2,-1⟩ 3)
private theorem c_18 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-802816) (573440) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-802816) (573440) (16384) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-819200) (573440) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitY3 t_13 t_20
private theorem c_21 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-5⟩ 7)) (.leaf ⟨1,4⟩ ⟨200,-68⟩ ⟨0,-1⟩ 2))
private theorem c_22 : checkTwoVarTree true (278528) (958464) (16384) (8192) (-819200) (540672) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-2,3⟩ ⟨122,44⟩ ⟨0,-3⟩ 7) (.splitY2 (.splitY3 (.leaf ⟨1,15⟩ ⟨164,-34⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨196,38⟩ ⟨-1,-9⟩ 3)) (.splitY3 (.leaf ⟨1,12⟩ ⟨176,-64⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨198,66⟩ ⟨1,-2⟩ 2))))) (.leaf ⟨1,4⟩ ⟨160,-42⟩ ⟨0,-1⟩ 3))
private theorem c_23 : checkTwoVarTree true (278528) (958464) (16384) (8192) (-819200) (573440) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (278528) (958464) (16384) (8192) (-819200) (557056) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.leaf ⟨0,3⟩ ⟨198,76⟩ ⟨1,-2⟩ 3)
private theorem c_25 : checkTwoVarTree true (278528) (974848) (16384) (8192) (-819200) (557056) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨-2,3⟩ ⟨154,88⟩ ⟨1,-2⟩ 4) (.leaf ⟨-1,4⟩ ⟨168,-32⟩ ⟨0,-1⟩ 4))
private theorem c_27 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-819200) (557056) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitX3 t_8 t_29
private theorem c_30 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-851968) (557056) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_8 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨166,-74⟩ ⟨0,-1⟩ 3))))) .skip)
private theorem c_31 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-884736) (622592) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,12⟩ ⟨174,-50⟩ ⟨0,-1⟩ 2)))) .skip) (.leaf ⟨-1,10⟩ ⟨160,-16⟩ ⟨0,-1⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨190,18⟩ ⟨-2,-9⟩ 8) (.leaf ⟨0,1⟩ ⟨160,48⟩ ⟨2,-9⟩ 4)) (.leaf ⟨-2,3⟩ ⟨172,70⟩ ⟨1,-2⟩ 3))))
private theorem c_32 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-835584) (606208) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨2,7⟩ ⟨112,-56⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨118,26⟩ ⟨-1,-5⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨166,44⟩ ⟨-1,-5⟩ 2)))))) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,1⟩ ⟨136,58⟩ ⟨2,-9⟩ 5) (.leaf ⟨0,1⟩ ⟨144,60⟩ ⟨2,-9⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,58⟩ ⟨1,-5⟩ 3) (.leaf ⟨-2,3⟩ ⟨132,74⟩ ⟨1,-1⟩ 2))))
private theorem c_33 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-802816) (606208) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨130,34⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨138,32⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨1,4⟩ ⟨160,-48⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨136,72⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,2⟩ ⟨138,-48⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,1⟩ ⟨210,80⟩ ⟨1,-1⟩ 3)))
private theorem c_34 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-802816) (606208) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-802816) (606208) (16384) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-819200) (606208) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨128,66⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨128,-32⟩ ⟨0,-1⟩ 2)))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨104,44⟩ ⟨0,-3⟩ 5) .skip) (.splitX2 (.leaf ⟨1,3⟩ ⟨210,-86⟩ ⟨-1,-2⟩ 3) (.leaf ⟨3,9⟩ ⟨180,-52⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,3⟩ ⟨140,28⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨172,52⟩ ⟨1,-11⟩ 4)) (.leaf ⟨0,1⟩ ⟨166,60⟩ ⟨2,-3⟩ 4)))))
private theorem c_37 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-819200) (638976) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-819200) (622592) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_31 t_38
private theorem c_39 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-851968) (622592) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_31 c_38
private def t_40 : TwoVarTree := .splitY3 t_30 t_39
private theorem c_40 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_30 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨116,-86⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨2,3⟩ ⟨112,-78⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨120,-70⟩ ⟨0,-1⟩ 3))))) (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨-1,7⟩ ⟨152,32⟩ ⟨1,0⟩ 2)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,7⟩ ⟨152,24⟩ ⟨1,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨0,5⟩ ⟨146,34⟩ ⟨1,0⟩ 2) (.leaf ⟨0,5⟩ ⟨132,26⟩ ⟨1,0⟩ 2))))) (.leaf ⟨-1,7⟩ ⟨144,16⟩ ⟨1,0⟩ 4)))
private theorem c_41 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-884736) (540672) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨94,-24⟩ ⟨0,-1⟩ 4))))
private theorem c_42 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-884736) (573440) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-884736) (557056) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,3⟩ ⟨112,-84⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨214,90⟩ ⟨1,-2⟩ 2)) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨92,-58⟩ ⟨0,-1⟩ 3) (.splitY2 (.splitX3 .skip (.leaf ⟨4,7⟩ ⟨128,-88⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,3⟩ ⟨112,-84⟩ ⟨0,-1⟩ 2))) (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨116,-66⟩ ⟨0,-1⟩ 3))) (.leaf ⟨3,7⟩ ⟨144,-66⟩ ⟨0,-1⟩ 3)))
private theorem c_44 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-819200) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨0,3⟩ ⟨202,76⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨2,7⟩ ⟨136,-52⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨0,-4⟩ 4)))
private theorem c_45 : checkTwoVarTree true (344064) (942080) (16384) (8192) (-819200) (557056) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,7⟩ ⟨128,-16⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨2,3⟩ ⟨106,-50⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,8⟩ ⟨156,-22⟩ ⟨0,-1⟩ 3))) (.leaf ⟨-1,8⟩ ⟨146,-26⟩ ⟨0,-1⟩ 8))
private theorem c_47 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-884736) (622592) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨136,-62⟩ ⟨0,-1⟩ 3))) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨92,-50⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,6⟩ ⟨96,-6⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,44⟩ ⟨1,-2⟩ 3))) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨128,42⟩ ⟨0,-5⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨160,62⟩ ⟨0,-11⟩ 8))))))
private theorem c_51 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-819200) (622592) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨106,-38⟩ ⟨0,-1⟩ 2))) .skip) (.leaf ⟨0,7⟩ ⟨128,-36⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.splitY3 (.leaf ⟨0,3⟩ ⟨104,-38⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨0,7⟩ ⟨120,-40⟩ ⟨0,-1⟩ 3)))))
private theorem c_52 : checkTwoVarTree true (376832) (925696) (16384) (8192) (-819200) (622592) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨122,-38⟩ ⟨0,-1⟩ 7) (.splitX3 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨120,-26⟩ ⟨0,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨172,34⟩ ⟨-1,-9⟩ 3)) (.leaf ⟨0,12⟩ ⟨176,-74⟩ ⟨0,-1⟩ 2)))))
private theorem c_53 : checkTwoVarTree true (376832) (942080) (16384) (8192) (-819200) (622592) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-819200) (622592) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-819200) (622592) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX3 t_50 t_55
private theorem c_56 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY3 t_49 t_56
private theorem c_57 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_49 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,4⟩ ⟨180,-32⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨136,64⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨218,-46⟩ ⟨-2,-5⟩ 3) (.splitY2 (.leaf ⟨3,24⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨188,80⟩ ⟨2,-9⟩ 3))))) (.leaf ⟨1,4⟩ ⟨156,-72⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨134,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨208,76⟩ ⟨1,-2⟩ 3)))
private theorem c_58 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-884736) (557056) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨202,82⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨204,-72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨154,-44⟩ ⟨0,-1⟩ 4))
private theorem c_59 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-819200) (557056) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (557056) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨156,-70⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨140,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,13⟩ ⟨144,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨186,50⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,12⟩ ⟨168,-62⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,3⟩ ⟨202,68⟩ ⟨1,-1⟩ 2)) (.leaf ⟨1,2⟩ ⟨154,-72⟩ ⟨0,-1⟩ 6)))
private theorem c_61 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (622592) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitX2 t_40 t_63
private theorem c_64 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_40 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨150,72⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,13⟩ ⟨140,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,6⟩ ⟨218,-16⟩ ⟨0,-1⟩ 7)) (.splitX2 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-3⟩ 5) (.leaf ⟨-1,2⟩ ⟨218,-20⟩ ⟨0,-1⟩ 5)))
private theorem c_65 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨180,68⟩ ⟨0,-12⟩ 4)) .skip) (.leaf ⟨0,1⟩ ⟨176,64⟩ ⟨0,-4⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨164,56⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,2⟩ ⟨32,1⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨168,72⟩ ⟨1,-4⟩ 8) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨1,-2⟩ 3) (.leaf ⟨-1,4⟩ ⟨218,-30⟩ ⟨0,-1⟩ 3))) (.leaf ⟨-1,6⟩ ⟨218,-24⟩ ⟨0,-1⟩ 4)))
private theorem c_66 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨202,-10⟩ ⟨0,-1⟩ 4) (.leaf ⟨-5,12⟩ ⟨152,42⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨0,-1⟩ 3))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨206,-84⟩ ⟨0,-1⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨212,84⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨190,62⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨214,84⟩ ⟨0,-1⟩ 3)))) .skip)
private theorem c_70 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-851968) (589824) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_64 t_71
private theorem c_72 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨146,12⟩ ⟨1,0⟩ 5) (.splitX3 .skip (.leaf ⟨3,3⟩ ⟨112,-68⟩ ⟨0,-1⟩ 5)))
private theorem c_73 : checkTwoVarTree true (409600) (925696) (16384) (8192) (-884736) (557056) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨148,-10⟩ ⟨1,0⟩ 2) (.leaf ⟨0,5⟩ ⟨180,40⟩ ⟨1,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨106,-56⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,5⟩ ⟨198,12⟩ ⟨0,-3⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨114,-60⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,28⟩ ⟨0,-4⟩ 4))))
private theorem c_74 : checkTwoVarTree true (409600) (942080) (16384) (8192) (-884736) (557056) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-884736) (557056) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨146,40⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨188,24⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨2,4⟩ ⟨202,-16⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨112,-30⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,4⟩ ⟨202,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨184,10⟩ ⟨0,-5⟩ 4)) (.leaf ⟨1,2⟩ ⟨112,-32⟩ ⟨0,-1⟩ 3)))) (.leaf ⟨1,2⟩ ⟨140,-40⟩ ⟨0,-1⟩ 3))
private theorem c_76 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-884736) (557056) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-884736) (557056) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨3,5⟩ ⟨146,-66⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,3⟩ ⟨146,-4⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,8⟩ ⟨168,-32⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨154,-6⟩ ⟨0,-1⟩ 3)))
private theorem c_78 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨122,-64⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨204,76⟩ ⟨3,-8⟩ 5)) .skip) (.leaf ⟨1,2⟩ ⟨154,-64⟩ ⟨0,-1⟩ 3)))
private theorem c_80 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-884736) (622592) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,5⟩ ⟨122,-66⟩ ⟨0,-1⟩ 4) (.splitX2 (.leaf ⟨0,1⟩ ⟨142,6⟩ ⟨-1,-4⟩ 6) (.leaf ⟨0,1⟩ ⟨218,20⟩ ⟨-1,-5⟩ 4))) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨154,80⟩ ⟨1,-2⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨-3,11⟩ ⟨142,16⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,4⟩ ⟨196,-48⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,4⟩ ⟨148,-64⟩ ⟨0,-1⟩ 3)))
private theorem c_81 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-819200) (622592) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.leaf ⟨1,2⟩ ⟨206,76⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨154,-36⟩ ⟨0,-1⟩ 3))
private theorem c_82 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-819200) (622592) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-819200) (622592) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitY3 t_79 t_84
private theorem c_85 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨188,-84⟩ ⟨0,-1⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨202,-72⟩ ⟨0,-1⟩ 2) .skip)) (.splitX2 (.leaf ⟨0,1⟩ ⟨170,32⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨0,-1⟩ 3)))
private theorem c_86 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-851968) (557056) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨170,-86⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨212,86⟩ ⟨1,-1⟩ 2)) (.leaf ⟨-5,12⟩ ⟨144,36⟩ ⟨0,0⟩ 8)) (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨200,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨184,48⟩ ⟨0,-1⟩ 4)))
private theorem c_87 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-851968) (622592) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨216,56⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨206,-88⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨3,6⟩ ⟨218,-6⟩ ⟨1,0⟩ 2) .skip)) (.splitX2 (.leaf ⟨2,2⟩ ⟨218,-80⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨0,-1⟩ 4)))
private theorem c_90 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨148,60⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,12⟩ ⟨134,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨176,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨184,14⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨164,32⟩ ⟨0,-1⟩ 6)))
private theorem c_91 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (491520) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_89 t_94
private theorem c_95 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-851968) (589824) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX2 t_72 t_97
private theorem c_98 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-851968) (589824) (65536) (65536) t_98 = true := combine_splitX2 (by decide) c_72 c_97

def s3_tree_240 : TwoVarTree := t_98
theorem s3_cert_240 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-851968) (589824) (65536) (65536) s3_tree_240 = true := c_98

end DualSmale
