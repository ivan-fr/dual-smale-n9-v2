import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,18⟩ ⟨210,62⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨7,14⟩ ⟨188,24⟩ ⟨1,-1⟩ 8) (.leaf ⟨3,16⟩ ⟨218,90⟩ ⟨1,-1⟩ 3))) (.leaf ⟨13,22⟩ ⟨218,-18⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,18⟩ ⟨218,82⟩ ⟨1,-1⟩ 2))) (.splitX2 (.leaf ⟨8,13⟩ ⟨218,12⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,9⟩ ⟨212,48⟩ ⟨0,-1⟩ 3)))
private theorem c_0 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-720896) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,12⟩ ⟨186,0⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨7,13⟩ ⟨188,2⟩ ⟨1,-2⟩ 3)) (.leaf ⟨6,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨6,16⟩ ⟨218,38⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨154,24⟩ ⟨1,-2⟩ 4) (.leaf ⟨5,10⟩ ⟨176,32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨6,14⟩ ⟨216,30⟩ ⟨1,-2⟩ 4))))
private theorem c_1 : checkTwoVarTree true (540672) (794624) (16384) (8192) (-753664) (622592) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨190,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,8⟩ ⟨190,40⟩ ⟨1,-2⟩ 5)) (.leaf ⟨13,39⟩ ⟨140,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,10⟩ ⟨170,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨5,4⟩ ⟨86,-42⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨7,37⟩ ⟨182,-20⟩ ⟨0,-1⟩ 5) (.leaf ⟨7,19⟩ ⟨66,-10⟩ ⟨0,0⟩ 3))))
private theorem c_2 : checkTwoVarTree true (540672) (811008) (16384) (8192) (-753664) (622592) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-753664) (622592) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨9,14⟩ ⟨218,24⟩ ⟨1,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,21⟩ ⟨218,34⟩ ⟨2,-1⟩ 2) (.leaf ⟨3,10⟩ ⟨154,42⟩ ⟨1,0⟩ 3)) (.leaf ⟨9,9⟩ ⟨214,-20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨8,12⟩ ⟨218,18⟩ ⟨1,-1⟩ 3)))
private theorem c_4 : checkTwoVarTree true (573440) (794624) (16384) (8192) (-753664) (622592) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨8,12⟩ ⟨218,24⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨208,32⟩ ⟨1,-2⟩ 5) (.leaf ⟨4,3⟩ ⟨96,-24⟩ ⟨0,-1⟩ 4)) (.leaf ⟨3,3⟩ ⟨134,-24⟩ ⟨0,-1⟩ 3)))
private theorem c_5 : checkTwoVarTree true (573440) (811008) (16384) (8192) (-753664) (622592) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-753664) (622592) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-753664) (622592) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨146,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨13,21⟩ ⟨176,-68⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨0,-1⟩ 3))) (.leaf ⟨7,20⟩ ⟨78,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨5,11⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨0,-1⟩ 3)))
private theorem c_8 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-688128) (622592) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-720896) (622592) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-720896) (589824) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,19⟩ ⟨218,44⟩ ⟨1,0⟩ 3) (.leaf ⟨3,8⟩ ⟨48,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,6⟩ ⟨76,-4⟩ ⟨0,0⟩ 5))
private theorem c_11 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-720896) (557056) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,8⟩ ⟨210,74⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,7⟩ ⟨204,-48⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨5,14⟩ ⟨218,42⟩ ⟨2,-1⟩ 2) (.leaf ⟨7,6⟩ ⟨168,-76⟩ ⟨0,-1⟩ 3))) (.leaf ⟨3,9⟩ ⟨154,26⟩ ⟨1,-1⟩ 2))
private theorem c_12 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-753664) (622592) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,23⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,6⟩ ⟨164,-76⟩ ⟨0,-1⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨194,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨0,-1⟩ 6)))
private theorem c_13 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-753664) (622592) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-753664) (622592) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 5))
private theorem c_15 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-688128) (622592) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-720896) (622592) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_11 t_16
private theorem c_17 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-720896) (589824) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitY2 t_10 t_17
private theorem c_18 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-720896) (589824) (65536) (65536) t_18 = true := combine_splitY2 (by decide) c_10 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,12⟩ ⟨63,6⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨214,18⟩ ⟨0,-1⟩ 8)) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_19 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-720896) (557056) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,12⟩ ⟨218,26⟩ ⟨1,-1⟩ 5) (.leaf ⟨5,13⟩ ⟨218,58⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨6,14⟩ ⟨218,50⟩ ⟨1,-1⟩ 2) (.leaf ⟨3,11⟩ ⟨214,90⟩ ⟨1,-1⟩ 2))) (.splitX2 (.leaf ⟨4,7⟩ ⟨212,50⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 3)))
private theorem c_20 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-720896) (622592) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-720896) (589824) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,7⟩ ⟨188,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,4⟩ ⟨218,-4⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,34⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 4)))
private theorem c_22 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-720896) (589824) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-720896) (589824) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-720896) (589824) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨8,12⟩ ⟨212,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨5,12⟩ ⟨128,8⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_25 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-589824) (589824) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (589824) (131072) (65536) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,9⟩ ⟨196,16⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨4,12⟩ ⟨218,54⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,6⟩ ⟨216,30⟩ ⟨1,-2⟩ 3)))))
private theorem c_27 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-770048) (671744) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨154,-20⟩ ⟨1,-1⟩ 5) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,33⟩ ⟨146,-22⟩ ⟨0,-1⟩ 4) .skip) (.splitY3 (.leaf ⟨5,15⟩ ⟨122,-34⟩ ⟨0,-1⟩ 3) .skip)) (.splitY2 (.leaf ⟨8,8⟩ ⟨202,-34⟩ ⟨0,-3⟩ 4) (.splitY3 (.leaf ⟨9,18⟩ ⟨172,-74⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨180,2⟩ ⟨0,-3⟩ 3))))))
private theorem c_28 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-737280) (671744) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨6,9⟩ ⟨190,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,10⟩ ⟨214,40⟩ ⟨1,-2⟩ 4)) (.leaf ⟨10,13⟩ ⟨166,-90⟩ ⟨0,-1⟩ 6))
private theorem c_29 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-737280) (671744) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-737280) (671744) (16384) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_27 t_30
private theorem c_31 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-753664) (671744) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨2,7⟩ ⟨152,36⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,8⟩ ⟨214,48⟩ ⟨1,-2⟩ 5)))))
private theorem c_32 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-753664) (704512) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-753664) (688128) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,25⟩ ⟨142,-76⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,8⟩ ⟨150,0⟩ ⟨0,-3⟩ 4)) (.leaf ⟨6,14⟩ ⟨218,6⟩ ⟨1,-2⟩ 2)) (.leaf ⟨3,5⟩ ⟨108,0⟩ ⟨0,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,9⟩ ⟨148,44⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨5,6⟩ ⟨108,-42⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨84,0⟩ ⟨0,-1⟩ 4))))
private theorem c_34 : checkTwoVarTree true (540672) (794624) (16384) (8192) (-688128) (688128) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨6,5⟩ ⟨160,-64⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨162,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,14⟩ ⟨218,40⟩ ⟨2,-3⟩ 2) (.splitY3 (.leaf ⟨2,3⟩ ⟨172,16⟩ ⟨0,-3⟩ 3) .skip)) (.leaf ⟨4,9⟩ ⟨208,20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,5⟩ ⟨152,-76⟩ ⟨0,-1⟩ 4)))
private theorem c_35 : checkTwoVarTree true (540672) (811008) (16384) (8192) (-688128) (688128) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-688128) (688128) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,7⟩ ⟨154,-6⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨3,8⟩ ⟨204,48⟩ ⟨1,-2⟩ 7) (.splitY2 (.leaf ⟨6,10⟩ ⟨176,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨3,10⟩ ⟨216,54⟩ ⟨1,-1⟩ 2))) (.leaf ⟨5,6⟩ ⟨152,-32⟩ ⟨0,-1⟩ 4)))
private theorem c_37 : checkTwoVarTree true (573440) (794624) (16384) (8192) (-688128) (688128) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨132,-52⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨104,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨168,0⟩ ⟨0,-1⟩ 3)))
private theorem c_38 : checkTwoVarTree true (573440) (811008) (16384) (8192) (-688128) (688128) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-688128) (688128) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-688128) (688128) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX3 t_33 t_40
private theorem c_41 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-720896) (688128) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_33 c_40
private def t_42 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨3,12⟩ ⟨218,66⟩ ⟨2,-3⟩ 3) (.leaf ⟨4,9⟩ ⟨218,34⟩ ⟨1,-3⟩ 3)))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨218,58⟩ ⟨1,-4⟩ 4))) (.leaf ⟨5,9⟩ ⟨218,20⟩ ⟨1,-3⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨5,11⟩ ⟨218,38⟩ ⟨1,-3⟩ 3) (.leaf ⟨6,3⟩ ⟨130,-68⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,5⟩ ⟨126,-8⟩ ⟨0,-1⟩ 5)))) (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨10,13⟩ ⟨218,-32⟩ ⟨1,-5⟩ 2)) .skip)))))
private theorem c_42 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-720896) (753664) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-720896) (720896) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨7,6⟩ ⟨144,-90⟩ ⟨0,-1⟩ 2)) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨216,8⟩ ⟨0,-5⟩ 4) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨218,18⟩ ⟨0,-5⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 4)) (.leaf ⟨7,6⟩ ⟨148,-80⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨10,15⟩ ⟨156,-72⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨128,-48⟩ ⟨0,-1⟩ 3) .skip)))))
private theorem c_44 : checkTwoVarTree true (540672) (827392) (16384) (8192) (-753664) (688128) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,9⟩ ⟨202,22⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,5⟩ ⟨212,40⟩ ⟨1,-3⟩ 3)) (.leaf ⟨3,3⟩ ⟨118,-52⟩ ⟨0,-1⟩ 3)) (.leaf ⟨6,7⟩ ⟨166,-86⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,2⟩ ⟨116,-80⟩ ⟨0,-1⟩ 2) .skip) (.leaf ⟨5,4⟩ ⟨118,-82⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,3⟩ ⟨124,-34⟩ ⟨0,-1⟩ 3))))
private theorem c_45 : checkTwoVarTree true (540672) (843776) (16384) (8192) (-753664) (688128) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-753664) (688128) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,7⟩ ⟨218,-66⟩ ⟨1,-1⟩ 3) (.leaf ⟨9,13⟩ ⟨160,-90⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨100,0⟩ ⟨0,-1⟩ 6)) (.splitX3 (.splitX2 .skip (.leaf ⟨3,19⟩ ⟨146,-22⟩ ⟨0,-1⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨8,9⟩ ⟨136,-90⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨212,4⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,4⟩ ⟨208,72⟩ ⟨1,-1⟩ 3))))
private theorem c_47 : checkTwoVarTree true (573440) (827392) (16384) (8192) (-753664) (688128) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨160,-86⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨218,8⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨174,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,20⟩ ⟨172,-10⟩ ⟨0,-1⟩ 5) (.leaf ⟨2,4⟩ ⟨140,-36⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,1⟩ ⟨102,0⟩ ⟨0,-1⟩ 5)))
private theorem c_48 : checkTwoVarTree true (573440) (843776) (16384) (8192) (-753664) (688128) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-753664) (688128) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-753664) (688128) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,7⟩ ⟨192,-76⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,15⟩ ⟨74,-10⟩ ⟨0,-2⟩ 2) (.leaf ⟨3,3⟩ ⟨120,-26⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,6⟩ ⟨156,-80⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨152,4⟩ ⟨0,-1⟩ 3))) (.leaf ⟨6,7⟩ ⟨186,-84⟩ ⟨0,-1⟩ 4))
private theorem c_51 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-688128) (688128) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨212,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 6)) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨0,-1⟩ 4))
private theorem c_52 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-688128) (688128) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-688128) (688128) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-720896) (688128) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨2,8⟩ ⟨218,78⟩ ⟨2,-3⟩ 4) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨146,-30⟩ ⟨0,-1⟩ 4)) .skip)))
private theorem c_55 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-753664) (753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,13⟩ ⟨218,58⟩ ⟨2,-1⟩ 2)) (.leaf ⟨7,10⟩ ⟨218,-20⟩ ⟨1,-3⟩ 2)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨150,78⟩ ⟨1,-2⟩ 4)))) (.leaf ⟨3,5⟩ ⟨154,2⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨5,9⟩ ⟨218,16⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨212,74⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,3⟩ ⟨212,90⟩ ⟨1,-2⟩ 5))) (.leaf ⟨2,5⟩ ⟨218,62⟩ ⟨1,-2⟩ 3)))
private theorem c_56 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-688128) (753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-720896) (753664) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-720896) (720896) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY2 t_43 t_58
private theorem c_59 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-720896) (720896) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_43 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,13⟩ ⟨212,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨4,9⟩ ⟨154,28⟩ ⟨1,-2⟩ 4)) (.leaf ⟨4,9⟩ ⟨154,42⟩ ⟨1,-1⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨5,10⟩ ⟨218,24⟩ ⟨1,-2⟩ 4) (.leaf ⟨8,9⟩ ⟨218,-10⟩ ⟨1,-2⟩ 2)))) (.leaf ⟨3,7⟩ ⟨154,42⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨10,9⟩ ⟨218,-32⟩ ⟨1,-2⟩ 2) (.leaf ⟨5,9⟩ ⟨218,34⟩ ⟨1,-1⟩ 2)))
private theorem c_60 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-753664) (688128) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨4,5⟩ ⟨140,-14⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))
private theorem c_61 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-688128) (688128) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-720896) (688128) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨154,10⟩ ⟨1,-1⟩ 3)) (.leaf ⟨5,7⟩ ⟨218,10⟩ ⟨1,-2⟩ 4))
private theorem c_63 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-753664) (753664) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨7,9⟩ ⟨218,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨4,5⟩ ⟨152,-12⟩ ⟨0,-1⟩ 4)) (.leaf ⟨7,13⟩ ⟨218,18⟩ ⟨2,-4⟩ 4)) (.leaf ⟨7,8⟩ ⟨218,-26⟩ ⟨1,-2⟩ 2)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨5,5⟩ ⟨212,-12⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,4⟩ ⟨122,-8⟩ ⟨0,-1⟩ 8)) (.leaf ⟨5,3⟩ ⟨192,-48⟩ ⟨0,-1⟩ 3)))
private theorem c_64 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-688128) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-720896) (753664) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-720896) (720896) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,5⟩ ⟨218,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,3⟩ ⟨204,-16⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨-1,2⟩ ⟨218,50⟩ ⟨1,-1⟩ 3) (.leaf ⟨5,3⟩ ⟨172,-48⟩ ⟨0,-1⟩ 3))) (.leaf ⟨3,3⟩ ⟨202,-48⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨172,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,24⟩ ⟨0,-1⟩ 3)))
private theorem c_67 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-753664) (688128) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.leaf ⟨3,3⟩ ⟨218,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 3))
private theorem c_68 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-688128) (688128) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-720896) (688128) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨218,26⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨204,40⟩ ⟨0,-1⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨3,3⟩ ⟨218,2⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,3⟩ ⟨214,-2⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)))
private theorem c_70 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-720896) (753664) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-720896) (720896) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-720896) (720896) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := .splitX2 t_59 t_72
private theorem c_73 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-720896) (720896) (65536) (65536) t_73 = true := combine_splitX2 (by decide) c_59 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,7⟩ ⟨154,-4⟩ ⟨0,-1⟩ 2) (.leaf ⟨15,38⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨8,7⟩ ⟨212,-64⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨212,48⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,12⟩ ⟨200,24⟩ ⟨0,0⟩ 2)))
private theorem c_74 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-589824) (688128) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,8⟩ ⟨86,12⟩ ⟨0,-2⟩ 7) (.splitX3 .skip (.leaf ⟨3,6⟩ ⟨114,2⟩ ⟨0,-2⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨3,10⟩ ⟨218,26⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,4⟩ ⟨184,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,10⟩ ⟨168,46⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,9⟩ ⟨218,22⟩ ⟨1,-2⟩ 2)) (.leaf ⟨4,3⟩ ⟨136,-48⟩ ⟨0,-1⟩ 4))))
private theorem c_75 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-622592) (753664) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,7⟩ ⟨180,-46⟩ ⟨0,-1⟩ 5) (.leaf ⟨5,15⟩ ⟨218,54⟩ ⟨2,-4⟩ 3)) (.splitY3 (.leaf ⟨3,5⟩ ⟨212,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨86,14⟩ ⟨0,-2⟩ 3)))
private theorem c_76 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-622592) (753664) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-622592) (753664) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨4,13⟩ ⟨218,46⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,4⟩ ⟨184,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨7,7⟩ ⟨214,-30⟩ ⟨0,-1⟩ 4))
private theorem c_78 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-557056) (753664) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-589824) (753664) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-589824) (720896) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨212,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,12⟩ ⟨168,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 4))
private theorem c_81 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-589824) (688128) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,19⟩ ⟨136,-10⟩ ⟨0,-2⟩ 2) (.leaf ⟨3,8⟩ ⟨218,38⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,19⟩ ⟨148,-10⟩ ⟨0,-2⟩ 4)) (.splitY2 (.leaf ⟨1,8⟩ ⟨212,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨192,56⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,64⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 2)))
private theorem c_82 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-589824) (753664) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-589824) (720896) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-589824) (720896) (65536) (65536) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,84⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨5,6⟩ ⟨200,-24⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨4,9⟩ ⟨166,2⟩ ⟨0,-2⟩ 4) (.leaf ⟨5,7⟩ ⟨212,-4⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨208,80⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨-1,-1⟩ 4))))
private theorem c_85 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-589824) (720896) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.leaf ⟨2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨-1,-1⟩ 7)) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 4)))
private theorem c_86 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-589824) (720896) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-589824) (720896) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-589824) (720896) (65536) (65536) t_88 = true := combine_splitX2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX3 t_73 t_88
private theorem c_89 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (720896) (131072) (65536) t_89 = true := combine_splitX3 (by decide) c_73 c_88
private def t_90 : TwoVarTree := .splitY3 t_26 t_89
private theorem c_90 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (655360) (131072) (131072) t_90 = true := combine_splitY3 (by decide) c_26 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,36⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨170,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨3,2⟩ ⟨218,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)))
private theorem c_91 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-720896) (589824) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,70⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_92 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-720896) (589824) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_94 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-720896) (589824) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_96 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-589824) (589824) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (589824) (131072) (65536) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,3⟩ ⟨144,-88⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨2,4⟩ ⟨154,42⟩ ⟨1,-2⟩ 3) (.splitX2 (.leaf ⟨4,3⟩ ⟨136,-84⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 3)))) (.leaf ⟨1,2⟩ ⟨140,-12⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨4,3⟩ ⟨184,-48⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,2⟩ ⟨218,-48⟩ ⟨0,-1⟩ 3)))
private theorem c_98 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-753664) (688128) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.leaf ⟨5,4⟩ ⟨216,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨0,-1⟩ 4))
private theorem c_99 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-688128) (688128) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-720896) (688128) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨218,60⟩ ⟨0,-5⟩ 3)) (.leaf ⟨1,3⟩ ⟨128,-16⟩ ⟨0,-1⟩ 3))) .skip) (.leaf ⟨0,4⟩ ⟨212,90⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨4,4⟩ ⟨194,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨81,-1⟩ ⟨0,-1⟩ 2)))
private theorem c_101 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-753664) (753664) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨178,22⟩ ⟨0,-2⟩ 3) (.leaf ⟨3,3⟩ ⟨168,-60⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,1⟩ ⟨218,6⟩ ⟨-1,-2⟩ 4)) (.leaf ⟨2,5⟩ ⟨218,22⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,3⟩ ⟨174,38⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨4,8⟩ ⟨218,24⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,2⟩ ⟨200,48⟩ ⟨0,-1⟩ 3)))
private theorem c_102 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-688128) (753664) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-720896) (753664) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_100 t_103
private theorem c_104 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-720896) (720896) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,2⟩ ⟨218,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨212,56⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,72⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,36⟩ ⟨-1,-1⟩ 3)))
private theorem c_105 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-720896) (688128) (65536) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨218,76⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨154,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,72⟩ ⟨0,-1⟩ 3)))
private theorem c_106 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-720896) (753664) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-720896) (720896) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY2 t_104 t_107
private theorem c_108 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-720896) (720896) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_104 c_107
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨0,-1⟩ 3) .skip))) .skip)
private theorem c_109 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-720896) (720896) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-720896) (720896) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨188,32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,56⟩ ⟨0,-1⟩ 4)))
private theorem c_111 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-589824) (720896) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY3 (.leaf ⟨3,3⟩ ⟨212,-60⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 2)))
private theorem c_112 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-589824) (720896) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-589824) (720896) (65536) (65536) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 2) .skip) (.leaf ⟨4,3⟩ ⟨212,-68⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_114 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-589824) (720896) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-589824) (720896) (65536) (65536) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX3 t_110 t_115
private theorem c_116 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (720896) (131072) (65536) t_116 = true := combine_splitX3 (by decide) c_110 c_115
private def t_117 : TwoVarTree := .splitY3 t_97 t_116
private theorem c_117 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (655360) (131072) (131072) t_117 = true := combine_splitY3 (by decide) c_97 c_116
private def t_118 : TwoVarTree := .splitY2 t_90 t_117
private theorem c_118 : checkTwoVarTree true (589824) (851968) (65536) (65536) (-655360) (655360) (131072) (131072) t_118 = true := combine_splitY2 (by decide) c_90 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,58⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_119 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-655360) (589824) (131072) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,7⟩ ⟨218,38⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,38⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_120 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-720896) (688128) (65536) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,3⟩ ⟨218,-60⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨192,32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,62⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3)))
private theorem c_121 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-720896) (753664) (65536) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-720896) (720896) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .skip
private theorem c_123 : checkTwoVarTree true (688128) (835584) (32768) (16384) (-720896) (720896) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (688128) (819200) (32768) (32768) (-720896) (720896) (65536) (65536) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree true (753664) (819200) (32768) (32768) (-720896) (720896) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-720896) (720896) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,3⟩ ⟨192,-60⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,3⟩ ⟨192,-60⟩ ⟨0,0⟩ 2))) .skip) .skip)
private theorem c_127 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-589824) (720896) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-655360) (720896) (131072) (65536) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitY3 t_119 t_128
private theorem c_129 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-655360) (655360) (131072) (131072) t_129 = true := combine_splitY3 (by decide) c_119 c_128
private def t_130 : TwoVarTree := .skip
private theorem c_130 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-655360) (655360) (131072) (131072) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-655360) (655360) (131072) (131072) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitX2 t_118 t_131
private theorem c_132 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-655360) (655360) (131072) (131072) t_132 = true := combine_splitX2 (by decide) c_118 c_131

def s3_tree_270 : TwoVarTree := t_132
theorem s3_cert_270 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-655360) (655360) (131072) (131072) s3_tree_270 = true := c_132

end DualSmale
