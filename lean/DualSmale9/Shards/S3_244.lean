import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,22⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨188,72⟩ ⟨5,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,30⟩ ⟨3,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,32⟩ ⟨3,-4⟩ 5))
private theorem c_0 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-753664) (540672) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨126,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨146,-4⟩ ⟨1,-2⟩ 6)) (.splitX2 (.leaf ⟨2,9⟩ ⟨196,0⟩ ⟨2,-2⟩ 5) (.leaf ⟨2,9⟩ ⟨136,0⟩ ⟨1,-1⟩ 5))) (.leaf ⟨1,2⟩ ⟨130,10⟩ ⟨2,-2⟩ 3))
private theorem c_1 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-753664) (540672) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-753664) (540672) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨192,36⟩ ⟨4,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨174,16⟩ ⟨3,-5⟩ 4))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨186,-16⟩ ⟨1,-8⟩ 7)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨182,-8⟩ ⟨2,-3⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-770048) (573440) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨164,-2⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,7⟩ ⟨166,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨3,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨176,-8⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨214,44⟩ ⟨4,-4⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨216,64⟩ ⟨3,-3⟩ 6) (.leaf ⟨1,2⟩ ⟨196,-10⟩ ⟨0,-2⟩ 3)))
private theorem c_4 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-737280) (573440) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-753664) (573440) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨204,-20⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨214,-8⟩ ⟨1,-4⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨198,-4⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨210,86⟩ ⟨3,-3⟩ 5)) (.leaf ⟨0,1⟩ ⟨172,16⟩ ⟨1,-2⟩ 3)))
private theorem c_7 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨154,-50⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨196,64⟩ ⟨4,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨184,-64⟩ ⟨0,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨208,-42⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,62⟩ ⟨3,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨188,-28⟩ ⟨1,-2⟩ 2))) (.leaf ⟨1,2⟩ ⟨216,-42⟩ ⟨0,-2⟩ 4)))
private theorem c_9 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-753664) (557056) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-60⟩ ⟨0,-1⟩ 3))
private theorem c_10 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-688128) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-720896) (557056) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨70,-6⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨184,2⟩ ⟨2,-3⟩ 3)) (.leaf ⟨3,8⟩ ⟨128,-2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,4⟩ ⟨150,-18⟩ ⟨-1,-7⟩ 2)) (.leaf ⟨1,1⟩ ⟨218,86⟩ ⟨3,-2⟩ 4))
private theorem c_13 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-753664) (540672) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,1⟩ ⟨192,32⟩ ⟨1,-3⟩ 7) (.splitX2 (.leaf ⟨5,10⟩ ⟨140,-56⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨85,4⟩ ⟨0,-1⟩ 3))) (.leaf ⟨3,6⟩ ⟨150,-34⟩ ⟨-1,-1⟩ 4))
private theorem c_14 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-753664) (540672) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-753664) (540672) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,2⟩ ⟨82,-4⟩ ⟨1,-3⟩ 3) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,64⟩ ⟨5,-6⟩ 3))) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨216,88⟩ ⟨4,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨216,68⟩ ⟨3,-3⟩ 3))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨86,4⟩ ⟨2,-2⟩ 2) (.leaf ⟨1,1⟩ ⟨174,-28⟩ ⟨-1,-7⟩ 3)) (.leaf ⟨1,4⟩ ⟨100,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨2,9⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_16 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-753664) (573440) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨176,56⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨184,34⟩ ⟨1,-7⟩ 3)) .skip) (.leaf ⟨1,4⟩ ⟨146,-2⟩ ⟨1,-3⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,26⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨109,17⟩ ⟨0,-1⟩ 4)))
private theorem c_17 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-753664) (573440) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-753664) (573440) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,68⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨162,-6⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨156,-16⟩ ⟨0,-1⟩ 3)))
private theorem c_20 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,84⟩ ⟨3,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨114,-86⟩ ⟨0,-2⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨212,56⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨124,58⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨190,90⟩ ⟨2,-1⟩ 2))) (.leaf ⟨0,1⟩ ⟨154,40⟩ ⟨1,-2⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-84⟩ ⟨-1,-1⟩ 3)))
private theorem c_22 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-720896) (557056) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_12 t_23
private theorem c_24 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-720896) (557056) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_12 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,38⟩ ⟨5,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨188,14⟩ ⟨3,-6⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨188,-44⟩ ⟨1,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨204,-36⟩ ⟨1,-7⟩ 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,6⟩ ⟨2,-3⟩ 8) (.leaf ⟨1,1⟩ ⟨200,-8⟩ ⟨2,-3⟩ 4))))
private theorem c_25 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-770048) (606208) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨214,56⟩ ⟨5,-5⟩ 3) .skip)) (.splitY3 (.leaf ⟨1,1⟩ ⟨176,14⟩ ⟨2,-5⟩ 4) .skip)) (.splitX2 (.splitY2 (.leaf ⟨3,7⟩ ⟨176,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨200,-28⟩ ⟨1,-8⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨136,-4⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨204,36⟩ ⟨4,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨168,-48⟩ ⟨0,-7⟩ 3))))
private theorem c_26 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-737280) (606208) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨2,-3⟩ 7) .skip) (.leaf ⟨1,2⟩ ⟨158,0⟩ ⟨2,-3⟩ 7))
private theorem c_27 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-737280) (606208) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-737280) (606208) (16384) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨186,56⟩ ⟨4,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨132,16⟩ ⟨2,-3⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨148,90⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,4⟩ ⟨218,0⟩ ⟨3,-5⟩ 5)))
private theorem c_29 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-737280) (606208) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-737280) (606208) (16384) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-753664) (606208) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨70,-6⟩ ⟨2,-4⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,34⟩ ⟨5,-6⟩ 5)) .skip))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨70,0⟩ ⟨1,-1⟩ 3))) .skip)) (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨146,-16⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨214,42⟩ ⟨5,-5⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨162,0⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨136,-8⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨192,24⟩ ⟨3,-3⟩ 2)))))
private theorem c_32 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-753664) (638976) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-753664) (622592) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨134,-10⟩ ⟨1,-1⟩ 3))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨168,-28⟩ ⟨0,-7⟩ 3)) (.leaf ⟨1,4⟩ ⟨80,0⟩ ⟨1,-1⟩ 5)) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨172,-48⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨188,-48⟩ ⟨-1,-7⟩ 4))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨2,2⟩ ⟨162,8⟩ ⟨1,-5⟩ 2) .skip) (.leaf ⟨1,1⟩ ⟨184,68⟩ ⟨3,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,14⟩ ⟨2,-3⟩ 5))))
private theorem c_34 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-753664) (606208) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨190,14⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨194,8⟩ ⟨1,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨168,90⟩ ⟨4,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨4,-3⟩ 4))
private theorem c_35 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-753664) (606208) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨196,76⟩ ⟨5,-6⟩ 3) (.leaf ⟨1,4⟩ ⟨100,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,2⟩ ⟨162,-6⟩ ⟨1,-5⟩ 2)) (.leaf ⟨3,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨154,2⟩ ⟨1,-2⟩ 3))
private theorem c_36 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-753664) (606208) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-753664) (606208) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-753664) (606208) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨188,-16⟩ ⟨2,-3⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨212,22⟩ ⟨3,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨194,-58⟩ ⟨-1,-7⟩ 3)))) .skip) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨208,80⟩ ⟨5,-6⟩ 7))))
private theorem c_39 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-770048) (638976) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨218,14⟩ ⟨2,-4⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,32⟩ ⟨3,-3⟩ 3))) .skip)) (.splitX2 (.leaf ⟨1,2⟩ ⟨206,22⟩ ⟨4,-5⟩ 7) (.splitY2 (.leaf ⟨1,4⟩ ⟨100,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨3,-4⟩ 3))))
private theorem c_40 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-737280) (638976) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-753664) (638976) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-753664) (622592) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX2 t_33 t_42
private theorem c_43 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-753664) (622592) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_33 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,86⟩ ⟨5,-7⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨154,42⟩ ⟨5,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨218,84⟩ ⟨6,-7⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨2,5⟩ ⟨176,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨204,-12⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨5,-7⟩ 5)))
private theorem c_44 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨142,8⟩ ⟨2,-3⟩ 2) (.leaf ⟨1,1⟩ ⟨186,62⟩ ⟨3,-3⟩ 2)) (.leaf ⟨0,1⟩ ⟨218,64⟩ ⟨3,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,5⟩ ⟨178,46⟩ ⟨6,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨138,40⟩ ⟨3,-3⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨156,90⟩ ⟨5,-4⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨126,68⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨170,82⟩ ⟨4,-4⟩ 3)))))
private theorem c_45 : checkTwoVarTree true (49152) (925696) (16384) (8192) (-688128) (622592) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨102,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,6⟩ ⟨168,-16⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,1⟩ ⟨212,-50⟩ ⟨0,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,52⟩ ⟨4,-7⟩ 5))
private theorem c_46 : checkTwoVarTree true (49152) (942080) (16384) (8192) (-688128) (622592) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨184,-2⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨204,-90⟩ ⟨-1,-5⟩ 5)) (.leaf ⟨0,1⟩ ⟨200,-2⟩ ⟨1,-4⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨144,8⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨114,20⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨200,32⟩ ⟨2,-3⟩ 3))) (.leaf ⟨0,1⟩ ⟨142,16⟩ ⟨1,-2⟩ 4)))
private theorem c_49 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-688128) (622592) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,9⟩ ⟨192,48⟩ ⟨4,-3⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,5⟩ ⟨150,0⟩ ⟨2,-3⟩ 8) .skip) (.leaf ⟨1,1⟩ ⟨158,-32⟩ ⟨0,-7⟩ 3)) (.leaf ⟨1,4⟩ ⟨118,0⟩ ⟨1,-2⟩ 6)) (.leaf ⟨0,3⟩ ⟨218,66⟩ ⟨3,-5⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨3,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨192,40⟩ ⟨3,-4⟩ 4)))
private theorem c_51 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨146,32⟩ ⟨3,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,2⟩ ⟨162,14⟩ ⟨1,-8⟩ 2) (.leaf ⟨3,8⟩ ⟨218,-20⟩ ⟨4,-5⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨93,13⟩ ⟨2,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨162,-4⟩ ⟨1,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨154,24⟩ ⟨1,-3⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨200,48⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨204,8⟩ ⟨1,-4⟩ 3))))
private theorem c_52 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,-12⟩ ⟨1,-4⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨186,14⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨156,0⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,1⟩ ⟨218,-24⟩ ⟨1,-4⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨2,-3⟩ 6) (.leaf ⟨0,1⟩ ⟨210,16⟩ ⟨1,-2⟩ 3)))
private theorem c_54 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-688128) (622592) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-688128) (622592) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitX3 t_43 t_56
private theorem c_57 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-720896) (622592) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_43 c_56
private def t_58 : TwoVarTree := .splitY3 t_24 t_57
private theorem c_58 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_24 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨118,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,6⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨38,-4⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-720896) (557056) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,62⟩ ⟨5,-5⟩ 5) (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨3,-4⟩ 6) (.splitY3 (.leaf ⟨0,1⟩ ⟨107,-7⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨186,90⟩ ⟨6,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨140,-12⟩ ⟨0,-1⟩ 3))))) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-28⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,-2⟩ 4)))
private theorem c_60 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-720896) (622592) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨208,-80⟩ ⟨1,-1⟩ 4)))
private theorem c_62 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,12⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨214,48⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_64 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-720896) (557056) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨172,-2⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-22⟩ ⟨2,-5⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨3,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-50⟩ ⟨0,-2⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨112,-64⟩ ⟨0,-1⟩ 3)))
private theorem c_65 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-720896) (622592) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-84⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨38,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 3)))
private theorem c_67 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_63 t_68
private theorem c_69 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-720896) (589824) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_63 c_68
private def t_70 : TwoVarTree := .splitY2 t_58 t_69
private theorem c_70 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-720896) (589824) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_58 c_69
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨0,3⟩ ⟨166,50⟩ ⟨1,-3⟩ 4) (.splitX3 (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨154,20⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,3⟩ ⟨138,16⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨144,-44⟩ ⟨0,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,5⟩ ⟨218,46⟩ ⟨1,-3⟩ 4))) (.leaf ⟨0,3⟩ ⟨194,58⟩ ⟨1,-2⟩ 3)))
private theorem c_71 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-753664) (557056) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨148,72⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨154,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨216,2⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,1⟩ ⟨198,84⟩ ⟨2,-3⟩ 3)))
private theorem c_72 : checkTwoVarTree true (147456) (942080) (16384) (8192) (-753664) (557056) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨214,0⟩ ⟨-1,-3⟩ 3) (.leaf ⟨-2,5⟩ ⟨190,76⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨0,4⟩ ⟨162,2⟩ ⟨-2,-5⟩ 4) (.leaf ⟨0,3⟩ ⟨178,28⟩ ⟨1,-2⟩ 2)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨162,0⟩ ⟨-1,-5⟩ 5))) (.leaf ⟨0,1⟩ ⟨90,60⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨1,-2⟩ 3)))
private theorem c_74 : checkTwoVarTree true (180224) (925696) (16384) (8192) (-753664) (557056) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨204,84⟩ ⟨1,-2⟩ 4) (.leaf ⟨-2,7⟩ ⟨156,54⟩ ⟨1,-1⟩ 3))
private theorem c_75 : checkTwoVarTree true (180224) (942080) (16384) (8192) (-753664) (557056) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨176,-28⟩ ⟨0,-1⟩ 5))
private theorem c_78 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,4⟩ ⟨186,12⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-84⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-84⟩ ⟨-1,-1⟩ 2)))
private theorem c_80 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-720896) (557056) (65536) (32768) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-2,5⟩ ⟨210,68⟩ ⟨0,-3⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨176,48⟩ ⟨1,-4⟩ 3) (.leaf ⟨-2,5⟩ ⟨166,80⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,3⟩ ⟨194,28⟩ ⟨0,-4⟩ 2)) (.leaf ⟨-2,3⟩ ⟨204,84⟩ ⟨0,-3⟩ 4))) (.leaf ⟨-2,5⟩ ⟨218,68⟩ ⟨0,-4⟩ 5))
private theorem c_82 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,27⟩ ⟨102,-2⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨168,54⟩ ⟨-1,-12⟩ 4) (.leaf ⟨0,1⟩ ⟨184,72⟩ ⟨-1,-12⟩ 5)) (.leaf ⟨0,1⟩ ⟨216,70⟩ ⟨-1,-3⟩ 3))) (.leaf ⟨0,8⟩ ⟨160,-36⟩ ⟨0,-1⟩ 4))
private theorem c_83 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-753664) (557056) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-753664) (557056) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 3))
private theorem c_85 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-688128) (557056) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-720896) (557056) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨212,-48⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,-32⟩ ⟨0,-1⟩ 4))
private theorem c_87 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-720896) (557056) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-720896) (557056) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_81 t_88
private theorem c_89 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (557056) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_81 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,12⟩ ⟨0,-2⟩ 8))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,9⟩ ⟨144,0⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨0,4⟩ ⟨186,24⟩ ⟨0,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨118,72⟩ ⟨1,-2⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,-56⟩ ⟨0,-3⟩ 4)))))
private theorem c_90 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-770048) (606208) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨158,10⟩ ⟨2,-5⟩ 2) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨154,42⟩ ⟨1,-3⟩ 2) .skip) (.leaf ⟨0,5⟩ ⟨194,6⟩ ⟨1,-4⟩ 4))) (.splitX2 (.leaf ⟨0,3⟩ ⟨182,88⟩ ⟨2,-7⟩ 2) (.leaf ⟨0,3⟩ ⟨210,38⟩ ⟨1,-2⟩ 3)))
private theorem c_91 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-737280) (606208) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-44⟩ ⟨0,-3⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨186,28⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,1⟩ ⟨162,-48⟩ ⟨-1,-6⟩ 3)) (.leaf ⟨0,1⟩ ⟨114,72⟩ ⟨1,-2⟩ 2))) (.leaf ⟨0,3⟩ ⟨218,28⟩ ⟨1,-3⟩ 3))
private theorem c_92 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-737280) (606208) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-737280) (606208) (16384) (16384) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-753664) (606208) (32768) (16384) t_94 = true := combine_splitX3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨196,34⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨216,6⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,7⟩ ⟨152,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,4⟩ ⟨136,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-3,-13⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨122,68⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨212,76⟩ ⟨1,-2⟩ 3)) (.leaf ⟨-1,4⟩ ⟨156,16⟩ ⟨1,-1⟩ 6)))
private theorem c_95 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-753664) (606208) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-753664) (606208) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,14⟩ ⟨1,-3⟩ 3) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨194,24⟩ ⟨1,-3⟩ 3))) .skip) (.leaf ⟨1,4⟩ ⟨170,-18⟩ ⟨1,-3⟩ 5)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,4⟩ ⟨162,2⟩ ⟨1,-5⟩ 5) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨182,-4⟩ ⟨0,-3⟩ 4) .skip) (.leaf ⟨0,4⟩ ⟨182,-8⟩ ⟨2,-3⟩ 5))) (.splitX2 (.leaf ⟨0,1⟩ ⟨130,58⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨128,70⟩ ⟨2,-3⟩ 3)))))
private theorem c_97 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-770048) (638976) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨182,10⟩ ⟨2,-6⟩ 6) (.leaf ⟨0,5⟩ ⟨210,4⟩ ⟨2,-4⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨218,-66⟩ ⟨2,-5⟩ 3)))) (.splitY3 (.splitY2 (.leaf ⟨0,3⟩ ⟨130,38⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨122,68⟩ ⟨2,-3⟩ 5)) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,14⟩ ⟨3,-3⟩ 3))))
private theorem c_98 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-737280) (638976) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨218,-58⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨81,-5⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨154,80⟩ ⟨3,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨182,16⟩ ⟨1,-4⟩ 3)))
private theorem c_99 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-737280) (638976) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-737280) (638976) (16384) (16384) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-753664) (638976) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-753664) (622592) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨196,52⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,2⟩ ⟨218,28⟩ ⟨0,-4⟩ 3)) .skip) (.leaf ⟨0,3⟩ ⟨214,28⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,3⟩ ⟨160,82⟩ ⟨1,-7⟩ 3))
private theorem c_103 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-753664) (606208) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,7⟩ ⟨108,-6⟩ ⟨0,-1⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨152,44⟩ ⟨-1,-12⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨110,40⟩ ⟨-1,-6⟩ 6) .skip) (.leaf ⟨1,7⟩ ⟨110,-26⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,3⟩ ⟨190,74⟩ ⟨1,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨168,60⟩ ⟨-1,-13⟩ 5) (.leaf ⟨0,1⟩ ⟨176,64⟩ ⟨-2,-13⟩ 4)) (.leaf ⟨0,1⟩ ⟨154,84⟩ ⟨1,-1⟩ 3)))
private theorem c_104 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-753664) (606208) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-753664) (606208) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨194,22⟩ ⟨0,-3⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,32⟩ ⟨1,-3⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,3⟩ ⟨196,18⟩ ⟨1,-4⟩ 2) (.leaf ⟨-6,15⟩ ⟨204,72⟩ ⟨2,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨112,68⟩ ⟨1,-3⟩ 3) (.splitY2 (.leaf ⟨-2,7⟩ ⟨218,38⟩ ⟨1,-3⟩ 2) (.leaf ⟨-1,4⟩ ⟨218,88⟩ ⟨2,-3⟩ 2)))) (.leaf ⟨1,2⟩ ⟨154,18⟩ ⟨0,-3⟩ 3)))
private theorem c_106 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-753664) (638976) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-753664) (622592) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨106,17⟩ ⟨0,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨186,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨192,22⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,2⟩ ⟨218,20⟩ ⟨0,-3⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨154,88⟩ ⟨3,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨0,-2⟩ 3))))
private theorem c_108 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-753664) (622592) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.leaf ⟨0,3⟩ ⟨188,62⟩ ⟨1,-3⟩ 3) (.leaf ⟨-2,3⟩ ⟨202,84⟩ ⟨2,-1⟩ 5))
private theorem c_109 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-753664) (622592) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-753664) (622592) (32768) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-753664) (622592) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := .splitX2 t_102 t_111
private theorem c_112 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-753664) (622592) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_102 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-2,7⟩ ⟨214,64⟩ ⟨1,-2⟩ 5) (.splitX3 (.leaf ⟨1,3⟩ ⟨214,60⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,3⟩ ⟨148,-6⟩ ⟨0,-3⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,16⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨176,86⟩ ⟨4,-3⟩ 6) (.leaf ⟨-1,4⟩ ⟨188,-8⟩ ⟨1,-2⟩ 6))))
private theorem c_113 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨120,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨200,-40⟩ ⟨1,-3⟩ 7) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨2,-3⟩ 3))) (.leaf ⟨0,3⟩ ⟨198,54⟩ ⟨1,-2⟩ 3))
private theorem c_114 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-688128) (622592) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-688128) (622592) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX2 (.leaf ⟨1,3⟩ ⟨218,-6⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-3⟩ 5))
private theorem c_116 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-688128) (622592) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-688128) (622592) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨154,6⟩ ⟨1,-3⟩ 2)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨0,8⟩ ⟨136,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨-1,2⟩ ⟨218,86⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨180,-32⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨0,-1⟩ 5)))
private theorem c_118 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-688128) (622592) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-688128) (622592) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX3 t_112 t_119
private theorem c_120 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (622592) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_112 c_119
private def t_121 : TwoVarTree := .splitY3 t_89 t_120
private theorem c_121 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (589824) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_89 c_120
private def t_122 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨204,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨212,-72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_122 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-720896) (557056) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨170,-34⟩ ⟨-1,-3⟩ 5) (.splitY3 (.leaf ⟨-1,7⟩ ⟨134,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨46,-4⟩ ⟨0,-2⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨190,42⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨166,32⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,4⟩ ⟨57,-4⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-72⟩ ⟨0,-1⟩ 3)))
private theorem c_123 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-720896) (622592) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_124 = true := combine_splitY3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨212,-16⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_125 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,64⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨154,64⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨1,-2⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2))))
private theorem c_127 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-720896) (589824) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-56⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_128 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-720896) (589824) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-720896) (589824) (65536) (65536) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_126 t_129
private theorem c_130 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-720896) (589824) (65536) (65536) t_130 = true := combine_splitX2 (by decide) c_126 c_129
private def t_131 : TwoVarTree := .splitY2 t_121 t_130
private theorem c_131 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-720896) (589824) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_121 c_130
private def t_132 : TwoVarTree := .splitX2 t_70 t_131
private theorem c_132 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-720896) (589824) (65536) (65536) t_132 = true := combine_splitX2 (by decide) c_70 c_131

def s3_tree_244 : TwoVarTree := t_132
theorem s3_cert_244 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-720896) (589824) (65536) (65536) s3_tree_244 = true := c_132

end DualSmale
