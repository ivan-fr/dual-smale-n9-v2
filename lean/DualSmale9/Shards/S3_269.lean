import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨4,9⟩ ⟨114,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨6,13⟩ ⟨184,4⟩ ⟨1,0⟩ 2)))))) .skip)
private theorem c_1 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-884736) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨1,22⟩ ⟨158,16⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨6,12⟩ ⟨140,16⟩ ⟨1,-1⟩ 8) (.leaf ⟨7,14⟩ ⟨170,16⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨5,11⟩ ⟨142,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-1,17⟩ ⟨172,48⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨190,24⟩ ⟨1,-1⟩ 5)))
private theorem c_2 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-819200) (540672) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨142,0⟩ ⟨1,-1⟩ 6))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,7⟩ ⟨126,0⟩ ⟨1,-2⟩ 6) .skip)) (.splitY2 (.leaf ⟨10,15⟩ ⟨170,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨7,13⟩ ⟨142,0⟩ ⟨1,-2⟩ 5))) (.leaf ⟨3,5⟩ ⟨140,4⟩ ⟨1,-1⟩ 4)))
private theorem c_3 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-819200) (573440) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-819200) (557056) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,12⟩ ⟨128,-2⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,7⟩ ⟨152,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,12⟩ ⟨166,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨8,23⟩ ⟨218,36⟩ ⟨1,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨144,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨8,17⟩ ⟨204,16⟩ ⟨1,0⟩ 5)))
private theorem c_5 : checkTwoVarTree true (573440) (794624) (16384) (8192) (-819200) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨6,19⟩ ⟨218,34⟩ ⟨1,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,9⟩ ⟨148,2⟩ ⟨1,-1⟩ 5) (.leaf ⟨5,9⟩ ⟨158,4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,13⟩ ⟨196,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨4,13⟩ ⟨214,86⟩ ⟨1,0⟩ 3)))
private theorem c_6 : checkTwoVarTree true (573440) (811008) (16384) (8192) (-819200) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-819200) (557056) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-819200) (557056) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (557056) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,13⟩ ⟨184,-12⟩ ⟨1,0⟩ 3))))) (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨192,-12⟩ ⟨1,-1⟩ 3))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨5,14⟩ ⟨178,18⟩ ⟨1,0⟩ 2) .skip)) (.leaf ⟨9,12⟩ ⟨200,-24⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨2,11⟩ ⟨154,58⟩ ⟨1,0⟩ 3) (.leaf ⟨5,9⟩ ⟨176,16⟩ ⟨1,-2⟩ 4))))) (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨186,16⟩ ⟨1,-2⟩ 3)))) .skip)))))
private theorem c_10 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (622592) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (589824) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,9⟩ ⟨136,0⟩ ⟨1,-1⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,11⟩ ⟨162,-14⟩ ⟨1,0⟩ 2) .skip) (.splitY3 (.leaf ⟨5,12⟩ ⟨182,4⟩ ⟨1,0⟩ 2) (.leaf ⟨-1,13⟩ ⟨160,44⟩ ⟨1,0⟩ 2))) (.leaf ⟨4,12⟩ ⟨162,4⟩ ⟨1,0⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,12⟩ ⟨186,18⟩ ⟨2,-1⟩ 2))))))
private theorem c_12 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-884736) (557056) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨5,9⟩ ⟨150,0⟩ ⟨1,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨170,0⟩ ⟨1,-1⟩ 3)))) (.leaf ⟨8,9⟩ ⟨206,-30⟩ ⟨1,0⟩ 8))
private theorem c_13 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-884736) (557056) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-884736) (557056) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,21⟩ ⟨196,60⟩ ⟨1,0⟩ 5) (.leaf ⟨5,12⟩ ⟨218,38⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨7,15⟩ ⟨206,22⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 7))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,13⟩ ⟨170,46⟩ ⟨1,0⟩ 3) (.leaf ⟨4,11⟩ ⟨198,20⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,4⟩ ⟨200,84⟩ ⟨1,-1⟩ 4))))
private theorem c_15 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-819200) (557056) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,14⟩ ⟨218,16⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨5,9⟩ ⟨198,8⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨206,72⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5))
private theorem c_16 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-819200) (557056) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-819200) (557056) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (557056) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨154,2⟩ ⟨1,-1⟩ 4)))
private theorem c_19 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-884736) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨4,14⟩ ⟨160,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨2,3⟩ ⟨194,4⟩ ⟨1,-2⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨142,14⟩ ⟨1,-2⟩ 3))))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨158,10⟩ ⟨1,-2⟩ 8)) (.splitX2 (.leaf ⟨0,3⟩ ⟨214,20⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,5⟩ ⟨208,44⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨3,5⟩ ⟨108,-48⟩ ⟨0,-1⟩ 3) .skip)) (.leaf ⟨4,6⟩ ⟨210,12⟩ ⟨1,-2⟩ 4)))))
private theorem c_20 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-819200) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨168,50⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,2⟩ ⟨204,40⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨150,16⟩ ⟨1,-2⟩ 5) (.leaf ⟨4,6⟩ ⟨184,24⟩ ⟨1,-2⟩ 3)) (.leaf ⟨3,7⟩ ⟨186,32⟩ ⟨1,-1⟩ 3)))) (.leaf ⟨4,7⟩ ⟨154,10⟩ ⟨1,-1⟩ 3))
private theorem c_21 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-819200) (622592) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-819200) (622592) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (622592) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (589824) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY2 t_11 t_24
private theorem c_25 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-851968) (589824) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_11 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,13⟩ ⟨168,16⟩ ⟨1,0⟩ 4) (.leaf ⟨1,17⟩ ⟨182,56⟩ ⟨1,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨4,8⟩ ⟨140,0⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨9,13⟩ ⟨204,-8⟩ ⟨1,0⟩ 2) (.leaf ⟨8,10⟩ ⟨194,-6⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨4,8⟩ ⟨158,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨2,4⟩ ⟨142,16⟩ ⟨1,-1⟩ 3)))))
private theorem c_26 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-884736) (557056) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨10,15⟩ ⟨218,-4⟩ ⟨1,0⟩ 2)) (.splitX2 (.leaf ⟨6,8⟩ ⟨162,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨10,13⟩ ⟨218,18⟩ ⟨1,0⟩ 2))) (.splitX3 .skip (.leaf ⟨10,13⟩ ⟨218,-12⟩ ⟨1,0⟩ 3))) (.leaf ⟨9,14⟩ ⟨218,-2⟩ ⟨1,0⟩ 2))
private theorem c_27 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-884736) (557056) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-884736) (557056) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,12⟩ ⟨158,64⟩ ⟨1,0⟩ 3) (.leaf ⟨5,13⟩ ⟨166,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨6,12⟩ ⟨218,46⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨6,12⟩ ⟨218,46⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6))) (.splitY2 (.leaf ⟨8,19⟩ ⟨218,38⟩ ⟨1,0⟩ 3) (.leaf ⟨5,10⟩ ⟨218,34⟩ ⟨1,-1⟩ 3)))
private theorem c_29 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-819200) (557056) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (557056) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,9⟩ ⟨218,-30⟩ ⟨1,-1⟩ 4)) .skip) (.splitY3 (.leaf ⟨9,8⟩ ⟨218,-44⟩ ⟨1,-1⟩ 3) .skip)))
private theorem c_31 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-884736) (622592) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨6,15⟩ ⟨184,-16⟩ ⟨1,-1⟩ 3) (.splitY3 (.leaf ⟨6,9⟩ ⟨162,0⟩ ⟨1,-2⟩ 5) .skip))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨2,16⟩ ⟨198,46⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨170,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨6,7⟩ ⟨144,2⟩ ⟨1,-1⟩ 3))))
private theorem c_32 : checkTwoVarTree true (606208) (794624) (16384) (8192) (-819200) (622592) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,7⟩ ⟨146,0⟩ ⟨1,-2⟩ 5) .skip) (.leaf ⟨5,9⟩ ⟨170,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨7,13⟩ ⟨218,4⟩ ⟨1,0⟩ 2)) (.leaf ⟨3,6⟩ ⟨218,34⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨218,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨4,7⟩ ⟨190,20⟩ ⟨1,-1⟩ 5)))
private theorem c_33 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-819200) (622592) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-819200) (622592) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.leaf ⟨10,9⟩ ⟨218,-34⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))
private theorem c_35 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-819200) (622592) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-819200) (622592) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (622592) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY3 t_30 t_37
private theorem c_38 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (589824) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_30 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨208,64⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨4,12⟩ ⟨218,78⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨2,15⟩ ⟨218,90⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,-1⟩ 5)))
private theorem c_39 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (557056) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨218,42⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨3,3⟩ ⟨218,2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨4,6⟩ ⟨218,42⟩ ⟨1,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨4,7⟩ ⟨218,18⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨196,90⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨214,90⟩ ⟨1,-1⟩ 6)))
private theorem c_40 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (622592) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (589824) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-851968) (589824) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX2 t_25 t_42
private theorem c_43 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-851968) (589824) (65536) (65536) t_43 = true := combine_splitX2 (by decide) c_25 c_42
private def t_44 : TwoVarTree := .splitX3 t_0 t_43
private theorem c_44 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (589824) (131072) (65536) t_44 = true := combine_splitX3 (by decide) c_0 c_43
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,3⟩ ⟨126,-60⟩ ⟨0,-1⟩ 4))))) .skip)) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨3,7⟩ ⟨154,34⟩ ⟨1,-1⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨4,6⟩ ⟨218,14⟩ ⟨1,-1⟩ 6) .skip) (.leaf ⟨1,2⟩ ⟨208,44⟩ ⟨1,-1⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨218,36⟩ ⟨1,-1⟩ 4) (.leaf ⟨5,3⟩ ⟨176,-76⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨4,6⟩ ⟨218,26⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨158,0⟩ ⟨0,-1⟩ 3)))) .skip))))
private theorem c_45 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (720896) (131072) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (655360) (131072) (131072) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-983040) (589824) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨202,20⟩ ⟨1,0⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,10⟩ ⟨208,48⟩ ⟨1,0⟩ 2))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨3,8⟩ ⟨200,20⟩ ⟨1,0⟩ 2)))) (.leaf ⟨4,7⟩ ⟨218,38⟩ ⟨1,0⟩ 3))
private theorem c_48 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-884736) (557056) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,8⟩ ⟨182,38⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,2⟩ ⟨174,76⟩ ⟨1,-1⟩ 5))
private theorem c_49 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-884736) (557056) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-884736) (557056) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,9⟩ ⟨214,72⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨204,90⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨218,58⟩ ⟨1,-1⟩ 4))
private theorem c_51 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-819200) (557056) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (557056) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨178,16⟩ ⟨1,-3⟩ 5)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨182,4⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨218,46⟩ ⟨1,-1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨154,26⟩ ⟨1,-1⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,44⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,3⟩ ⟨188,-64⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,6⟩ ⟨208,70⟩ ⟨1,0⟩ 3))) (.leaf ⟨3,5⟩ ⟨218,42⟩ ⟨1,-1⟩ 4)))
private theorem c_53 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (622592) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (589824) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨218,10⟩ ⟨1,0⟩ 3) (.leaf ⟨5,12⟩ ⟨136,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨4,4⟩ ⟨186,-40⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨188,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨198,16⟩ ⟨0,-1⟩ 4)))
private theorem c_55 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-851968) (557056) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,2⟩ ⟨160,-88⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨2,2⟩ ⟨218,-72⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨0,-1⟩ 4)))
private theorem c_56 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-851968) (622592) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-851968) (589824) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-851968) (589824) (65536) (65536) t_58 = true := combine_splitY2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨218,34⟩ ⟨1,0⟩ 2) .skip) (.splitX2 (.leaf ⟨3,6⟩ ⟨218,50⟩ ⟨1,-1⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨188,90⟩ ⟨1,-1⟩ 4) .skip) (.splitX2 (.leaf ⟨3,4⟩ ⟨218,26⟩ ⟨1,-1⟩ 2) .skip))) .skip)
private theorem c_59 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-851968) (589824) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-851968) (589824) (65536) (65536) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_47 t_60
private theorem c_61 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (589824) (131072) (65536) t_61 = true := combine_splitX3 (by decide) c_47 c_60
private def t_62 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨4,5⟩ ⟨218,-30⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,4⟩ ⟨212,70⟩ ⟨1,-1⟩ 4)) (.leaf ⟨3,4⟩ ⟨218,10⟩ ⟨1,-1⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,2⟩ ⟨210,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,5⟩ ⟨206,36⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨208,36⟩ ⟨0,-1⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 6) .skip)) .skip) .skip)))
private theorem c_62 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (720896) (131072) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (655360) (131072) (131072) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_46 t_63
private theorem c_64 : checkTwoVarTree true (589824) (851968) (65536) (65536) (-917504) (655360) (131072) (131072) t_64 = true := combine_splitY2 (by decide) c_46 c_63
private def t_65 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨7,11⟩ ⟨116,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,10⟩ ⟨218,50⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,11⟩ ⟨126,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨4,5⟩ ⟨218,26⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨6,11⟩ ⟨218,44⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))) .skip) .skip))
private theorem c_65 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (589824) (131072) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨6,7⟩ ⟨218,12⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨0,-1⟩ 4))) .skip) .skip) .skip))
private theorem c_66 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (720896) (131072) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (655360) (131072) (131072) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-917504) (655360) (131072) (131072) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-917504) (655360) (131072) (131072) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-917504) (655360) (131072) (131072) t_70 = true := combine_splitX2 (by decide) c_64 c_69

def s3_tree_269 : TwoVarTree := t_70
theorem s3_cert_269 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-917504) (655360) (131072) (131072) s3_tree_269 = true := c_70

end DualSmale
