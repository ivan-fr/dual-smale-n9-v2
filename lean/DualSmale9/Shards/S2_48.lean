import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-983040) (589824) (65536) (65536) (-393216) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨128,-54⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-28⟩ ⟨0,1⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨176,44⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨136,-82⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨138,-42⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨124,-14⟩ ⟨0,1⟩ ⟨0,0⟩ 5))))
private theorem c_1 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (-393216) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨142,-88⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (-393216) (-851968) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (-393216) (-917504) (131072) (131072) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (-393216) (-917504) (131072) (131072) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree false (-983040) (589824) (65536) (65536) (-131072) (-917504) (131072) (131072) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.leaf ⟨168,60⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨122,-42⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitY3 (.splitX3 (.leafQ3 3) (.splitY3 .skip (.leafQ3 4))) (.leaf ⟨132,-28⟩ ⟨0,1⟩ ⟨0,0⟩ 2))) (.leaf ⟨154,-28⟩ ⟨0,1⟩ ⟨0,1⟩ 2)))
private theorem c_6 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (-196608) (-983040) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨122,46⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨182,-50⟩ ⟨0,0⟩ 7))
private theorem c_7 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (-98304) (-1015808) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leafQ3 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨212,-64⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨214,-48⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leafQ3 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 5))) (.leaf ⟨-1,0⟩ ⟨168,-26⟩ ⟨0,0⟩ 6)))
private theorem c_8 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (-98304) (-1015808) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (-98304) (-1015808) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨150,-24⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨164,-22⟩ ⟨-1,0⟩ 4))
private theorem c_10 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (-32768) (-1015808) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨212,-46⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨130,-12⟩ ⟨-1,0⟩ 3) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨126,-12⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨-1,0⟩ ⟨144,-14⟩ ⟨-1,0⟩ 4))
private theorem c_11 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (-32768) (-1015808) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-12⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,-6⟩ ⟨-1,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-16⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨122,-8⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,-1⟩ ⟨130,54⟩ ⟨0,0⟩ 5))
private theorem c_12 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (-32768) (-1015808) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (-32768) (-1015808) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (-32768) (-1015808) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitX3 t_9 t_14
private theorem c_15 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 1)
private theorem c_16 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (-65536) (-950272) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (-65536) (-983040) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨124,36⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_18 : checkTwoVarTree false (-901120) (573440) (16384) (16384) (-98304) (-1015808) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leafQ3 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨164,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨146,14⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,-1⟩ ⟨132,40⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leafQ3 4) (.splitX2 (.leaf ⟨0,-1⟩ ⟨120,22⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨160,-38⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree false (-868352) (573440) (16384) (16384) (-98304) (-1015808) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (-98304) (-1015808) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨146,58⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨142,-10⟩ ⟨-1,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨120,22⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨150,-10⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,-1⟩ ⟨122,74⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (-32768) (-1015808) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_23 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (-65536) (-950272) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (-65536) (-983040) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_17 t_24
private theorem c_25 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (-65536) (-983040) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨118,-30⟩ ⟨0,1⟩ ⟨0,2⟩ 3)) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 4)) .skip)) (.leaf ⟨128,-40⟩ ⟨0,1⟩ ⟨0,2⟩ 2))) (.leaf ⟨150,-46⟩ ⟨0,1⟩ ⟨0,2⟩ 2))
private theorem c_26 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-98304) (-1015808) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨204,-28⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-16⟩ 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-40⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-32⟩ 4)) .skip) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_27 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-49152) (-1032192) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨190,-10⟩ 4) (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨178,-12⟩ 4)) .skip) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-16384) (-1032192) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-32768) (-1032192) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.leaf ⟨114,0⟩ ⟨0,1⟩ ⟨-1,2⟩ 3)
private theorem c_30 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-32768) (-999424) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-32768) (-1015808) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_26 t_31
private theorem c_32 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-65536) (-1015808) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := (.leaf ⟨130,16⟩ ⟨0,1⟩ ⟨-1,2⟩ 3)
private theorem c_33 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-65536) (-950272) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (-65536) (-983040) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_25 t_34
private theorem c_35 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (-65536) (-983040) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_25 c_34
private def t_36 : TwoVarTree := .splitX3 t_6 t_35
private theorem c_36 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (-131072) (-983040) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_6 c_35
private def t_37 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_37 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (-131072) (-851968) (131072) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (-131072) (-917504) (131072) (131072) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨134,-30⟩ ⟨0,1⟩ ⟨0,0⟩ 4))
private theorem c_39 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (-196608) (-983040) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨128,32⟩ ⟨0,0⟩ 6) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨180,42⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_40 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (-65536) (-983040) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨160,-48⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨152,-18⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,-1⟩ ⟨116,18⟩ ⟨0,0⟩ 6)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨168,-64⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨168,-64⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_41 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (-98304) (-1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨140,-36⟩ ⟨0,1⟩ ⟨0,2⟩ 2))) (.leaf ⟨152,-22⟩ ⟨0,1⟩ ⟨0,2⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))
private theorem c_42 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (-98304) (-1015808) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (-98304) (-1015808) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨142,-6⟩ ⟨-1,0⟩ 7)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨126,90⟩ ⟨0,0⟩ 8) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨118,-8⟩ ⟨0,1⟩ ⟨0,2⟩ 6))
private theorem c_44 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (-32768) (-1015808) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (-65536) (-1015808) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 1)
private theorem c_46 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (-65536) (-950272) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (-65536) (-983040) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.leaf ⟨124,-12⟩ ⟨0,1⟩ ⟨0,2⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (-65536) (-983040) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (-65536) (-983040) (65536) (65536) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_40 t_49
private theorem c_50 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (-65536) (-983040) (65536) (65536) t_50 = true := combine_splitX2 (by decide) c_40 c_49
private def t_51 : TwoVarTree := .splitX3 t_39 t_50
private theorem c_51 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (-131072) (-983040) (131072) (65536) t_51 = true := combine_splitX3 (by decide) c_39 c_50
private def t_52 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_52 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (-131072) (-851968) (131072) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (-131072) (-917504) (131072) (131072) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_38 t_53
private theorem c_54 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (-131072) (-917504) (131072) (131072) t_54 = true := combine_splitY2 (by decide) c_38 c_53
private def t_55 : TwoVarTree := .splitX2 t_5 t_54
private theorem c_55 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (-131072) (-917504) (131072) (131072) t_55 = true := combine_splitX2 (by decide) c_5 c_54
private def t_56 : TwoVarTree := .splitX3 t_4 t_55
private theorem c_56 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (-262144) (-917504) (262144) (131072) t_56 = true := combine_splitX3 (by decide) c_4 c_55
private def t_57 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_57 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (-262144) (-655360) (262144) (131072) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (-262144) (-786432) (262144) (262144) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨148,-26⟩ ⟨0,1⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_59 : checkTwoVarTree false (-917504) (720896) (131072) (65536) (-262144) (-786432) (262144) (262144) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (-262144) (-786432) (262144) (262144) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨180,-4⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨158,32⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨192,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2))))))
private theorem c_61 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-458752) (-983040) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨142,0⟩ ⟨0,1⟩ ⟨0,1⟩ 4)))) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨146,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_62 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-327680) (-1015808) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨150,10⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨202,14⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨210,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨184,16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨218,90⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))
private theorem c_63 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-327680) (-950272) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-327680) (-983040) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-393216) (-983040) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨188,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨188,6⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨176,24⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨200,36⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-393216) (-851968) (131072) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-393216) (-917504) (131072) (131072) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨204,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨176,32⟩ ⟨0,1⟩ ⟨-1,1⟩ 2))) (.splitX2 (.splitY3 (.leaf ⟨158,-30⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨196,22⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨200,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4))) (.splitY3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_68 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (-196608) (-983040) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨186,-36⟩ ⟨0,1⟩ ⟨-1,2⟩ 2)) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨156,-34⟩ ⟨0,1⟩ ⟨0,2⟩ 3) (.splitY3 (.leaf ⟨154,-28⟩ ⟨0,1⟩ ⟨0,2⟩ 4) (.leaf ⟨186,-2⟩ ⟨0,1⟩ ⟨0,2⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨148,-8⟩ ⟨1,1⟩ ⟨-1,1⟩ 2)))) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (-65536) (-983040) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (-131072) (-983040) (131072) (65536) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_71 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (-131072) (-851968) (131072) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (-131072) (-917504) (131072) (131072) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨180,-34⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨176,24⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨162,-10⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨184,16⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨160,32⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_73 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (-131072) (-983040) (131072) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_74 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (-131072) (-851968) (131072) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (-131072) (-917504) (131072) (131072) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨200,54⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨218,42⟩ ⟨1,1⟩ ⟨0,1⟩ 3))) (.leaf ⟨212,84⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨164,-10⟩ ⟨1,1⟩ ⟨0,2⟩ 6) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨190,56⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨176,32⟩ ⟨1,1⟩ ⟨0,0⟩ 4))))) (.leaf ⟨218,66⟩ ⟨1,1⟩ ⟨-1,2⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_76 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (-131072) (-917504) (131072) (131072) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (-131072) (-917504) (131072) (131072) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY2 t_72 t_77
private theorem c_78 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-131072) (-917504) (131072) (131072) t_78 = true := combine_splitY2 (by decide) c_72 c_77
private def t_79 : TwoVarTree := .splitX3 t_67 t_78
private theorem c_79 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-262144) (-917504) (262144) (131072) t_79 = true := combine_splitX3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)
private theorem c_80 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-262144) (-655360) (262144) (131072) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-262144) (-786432) (262144) (262144) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_60 t_81
private theorem c_82 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-262144) (-786432) (262144) (262144) t_82 = true := combine_splitX2 (by decide) c_60 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree false (-917504) (917504) (131072) (131072) (-262144) (-786432) (262144) (262144) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨212,-58⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨212,-84⟩ ⟨1,1⟩ ⟨0,0⟩ 4)))
private theorem c_84 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-393216) (-917504) (131072) (131072) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_85 : checkTwoVarTree false (-720896) (851968) (65536) (65536) (-131072) (-917504) (131072) (131072) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨140,16⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨180,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨178,-2⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨190,32⟩ ⟨1,1⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_86 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (-131072) (-917504) (131072) (131072) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-131072) (-917504) (131072) (131072) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_84 t_87
private theorem c_88 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-262144) (-917504) (262144) (131072) t_88 = true := combine_splitX3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_89 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-262144) (-655360) (262144) (131072) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-262144) (-786432) (262144) (262144) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree false (-655360) (983040) (131072) (65536) (-262144) (-786432) (262144) (262144) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-655360) (917504) (131072) (131072) (-262144) (-786432) (262144) (262144) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_83 t_92
private theorem c_93 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (-262144) (-786432) (262144) (262144) t_93 = true := combine_splitX2 (by decide) c_83 c_92
private def t_94 : TwoVarTree := .splitY2 t_82 t_93
private theorem c_94 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-262144) (-786432) (262144) (262144) t_94 = true := combine_splitY2 (by decide) c_82 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨218,90⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_95 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-262144) (-917504) (262144) (131072) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨212,32⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨212,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨170,-80⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨218,-2⟩ ⟨0,1⟩ ⟨0,-1⟩ 5)))
private theorem c_96 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-393216) (-983040) (131072) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨212,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 4) .skip) (.splitY2 (.leaf ⟨210,20⟩ ⟨2,0⟩ ⟨1,0⟩ 6) (.leaf ⟨218,-84⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_97 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-393216) (-851968) (131072) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-393216) (-917504) (131072) (131072) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨204,88⟩ ⟨1,0⟩ ⟨2,2⟩ 3) .skip)) .skip)) (.splitX2 (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨98,8⟩ ⟨0,0⟩ ⟨1,0⟩ 4) (.leaf ⟨204,74⟩ ⟨1,0⟩ ⟨1,0⟩ 2))) (.leaf ⟨218,2⟩ ⟨1,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨86,8⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5))))
private theorem c_99 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-393216) (-983040) (131072) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨212,-24⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)))
private theorem c_100 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-458752) (-851968) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨218,-72⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨196,-72⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3)))
private theorem c_101 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-458752) (-851968) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-458752) (-851968) (65536) (65536) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 6))
private theorem c_103 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-327680) (-851968) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-393216) (-851968) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY3 t_99 t_104
private theorem c_105 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-393216) (-917504) (131072) (131072) t_105 = true := combine_splitY3 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX2 t_98 t_105
private theorem c_106 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-393216) (-917504) (131072) (131072) t_106 = true := combine_splitX2 (by decide) c_98 c_105
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨212,76⟩ ⟨1,1⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨202,72⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨214,86⟩ ⟨1,1⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨160,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨204,16⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_107 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-131072) (-983040) (131072) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_108 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-131072) (-851968) (131072) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-131072) (-917504) (131072) (131072) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨98,-8⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨204,-74⟩ ⟨1,0⟩ ⟨1,0⟩ 2)) .skip) (.leaf ⟨218,-2⟩ ⟨1,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨86,-8⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨122,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_110 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (-131072) (-917504) (131072) (131072) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-131072) (-917504) (131072) (131072) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨200,84⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨204,88⟩ ⟨1,0⟩ ⟨2,2⟩ 3) .skip)) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 2)))))
private theorem c_112 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-131072) (-983040) (131072) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨218,48⟩ ⟨1,0⟩ ⟨1,1⟩ 4) (.splitY2 (.leaf ⟨206,20⟩ ⟨1,-1⟩ ⟨1,1⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨150,20⟩ ⟨1,-2⟩ ⟨1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 2))))) (.splitX2 (.splitY3 (.leaf ⟨200,88⟩ ⟨1,0⟩ ⟨0,2⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨218,-4⟩ ⟨1,-1⟩ ⟨1,0⟩ 3)))
private theorem c_113 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-131072) (-983040) (131072) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-131072) (-983040) (131072) (65536) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_115 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-131072) (-851968) (131072) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY3 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-131072) (-917504) (131072) (131072) t_116 = true := combine_splitY3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX2 t_111 t_116
private theorem c_117 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-131072) (-917504) (131072) (131072) t_117 = true := combine_splitX2 (by decide) c_111 c_116
private def t_118 : TwoVarTree := .splitX3 t_106 t_117
private theorem c_118 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-262144) (-917504) (262144) (131072) t_118 = true := combine_splitX3 (by decide) c_106 c_117
private def t_119 : TwoVarTree := .splitY2 t_95 t_118
private theorem c_119 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-262144) (-917504) (262144) (131072) t_119 = true := combine_splitY2 (by decide) c_95 c_118
private def t_120 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip))) .skip)
private theorem c_120 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-262144) (-655360) (262144) (131072) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY3 t_119 t_120
private theorem c_121 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-262144) (-786432) (262144) (262144) t_121 = true := combine_splitY3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX2 t_94 t_121
private theorem c_122 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (-262144) (-786432) (262144) (262144) t_122 = true := combine_splitX2 (by decide) c_94 c_121

def s2_tree_48 : TwoVarTree := t_122
theorem s2_cert_48 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (-262144) (-786432) (262144) (262144) s2_tree_48 = true := c_122

end DualSmale
