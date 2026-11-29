import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-108⟩ 7) (.splitY3 (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨39,-114⟩ 2) (.leaf ⟨11,62⟩ ⟨0,0⟩ ⟨64,4⟩ 3))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨122,18⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨108,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 8)) (.splitY3 (.leaf ⟨144,8⟩ ⟨0,0⟩ ⟨39,-129⟩ 2) (.leaf ⟨26,115⟩ ⟨0,0⟩ ⟨128,-2⟩ 3))))
private theorem c_0 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (540672) (802816) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨13,59⟩ ⟨0,0⟩ ⟨64,-2⟩ 3) (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨31,-136⟩ 6))
private theorem c_1 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (573440) (802816) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (557056) (802816) (32768) (16384) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨12,143⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leaf ⟨60,-14⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3)) (.splitY3 (.leaf ⟨120,-26⟩ ⟨0,0⟩ ⟨-3,-127⟩ 3) (.leaf ⟨23,103⟩ ⟨0,0⟩ ⟨128,-6⟩ 6)))
private theorem c_3 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (557056) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (557056) (802816) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,6⟩ ⟨0,0⟩ ⟨42,-121⟩ 3) (.leaf ⟨108,-16⟩ ⟨0,0⟩ ⟨3,-128⟩ 4)) (.splitY3 (.leaf ⟨100,-16⟩ ⟨0,0⟩ ⟨3,-120⟩ 3) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨32,4⟩ 3) (.leaf ⟨1,112⟩ ⟨0,0⟩ ⟨128,22⟩ 4)) (.splitY3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨29,-127⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-64⟩ 3))))
private theorem c_5 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (557056) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (802816) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨104,-20⟩ ⟨0,0⟩ ⟨-5,-128⟩ 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-128⟩ 3) (.splitX2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3))))
private theorem c_7 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (540672) (835584) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨-1,93⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX3 (.leaf ⟨23,74⟩ ⟨0,0⟩ ⟨124,-8⟩ 3) (.leaf ⟨31,78⟩ ⟨0,0⟩ ⟨140,-32⟩ 3))) (.splitX2 (.leaf ⟨-1,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,47⟩ ⟨0,0⟩ ⟨64,0⟩ 4))))
private theorem c_8 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (573440) (835584) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (557056) (835584) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨54,-10⟩ ⟨0,0⟩ ⟨-1,-64⟩ 4) (.leaf ⟨26,101⟩ ⟨0,0⟩ ⟨128,-10⟩ 5)) .skip) .skip)
private theorem c_10 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (557056) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (557056) (835584) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨-13,-144⟩ 8) (.leaf ⟨5,89⟩ ⟨0,0⟩ ⟨128,-8⟩ 7)) (.leaf ⟨10,45⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨5,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨5,92⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨14,59⟩ ⟨0,1⟩ ⟨218,40⟩ 3)))
private theorem c_12 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (557056) (835584) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨9,-144⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨22,89⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.leaf ⟨11,45⟩ ⟨0,0⟩ ⟨64,0⟩ 6))) (.splitY3 (.splitY2 .skip (.leaf ⟨7,92⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip))
private theorem c_13 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (557056) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (557056) (835584) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (835584) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY3 t_6 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (819200) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_6 c_15
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 4)) (.splitX2 (.leaf ⟨3,11⟩ ⟨0,0⟩ ⟨16,0⟩ 5) (.leaf ⟨25,88⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_17 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (606208) (802816) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨8,93⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨9,92⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨9,94⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_18 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (638976) (794624) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨39,58⟩ ⟨0,0⟩ ⟨112,-34⟩ 3) (.leaf ⟨27,59⟩ ⟨0,0⟩ ⟨120,-8⟩ 3)) (.splitX3 (.leaf ⟨39,74⟩ ⟨0,0⟩ ⟨136,-26⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨55,-158⟩ 3) (.leaf ⟨27,60⟩ ⟨0,0⟩ ⟨128,-4⟩ 3)) (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨27,-79⟩ 3) .skip)))
private theorem c_19 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (638976) (811008) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (638976) (802816) (16384) (16384) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (622592) (802816) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 3) .skip) .skip)
private theorem c_22 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (622592) (802816) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (622592) (802816) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 3) (.leaf ⟨25,89⟩ ⟨0,0⟩ ⟨128,0⟩ 7))
private theorem c_24 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (606208) (802816) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨104,10⟩ ⟨0,0⟩ ⟨71,-158⟩ 3) (.leaf ⟨25,63⟩ ⟨0,0⟩ ⟨124,-6⟩ 3)) (.leaf ⟨10,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨28,-79⟩ 3) (.leaf ⟨80,6⟩ ⟨0,0⟩ ⟨63,-141⟩ 3)) (.splitX3 (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨51,-158⟩ 3) (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨33,-86⟩ 3))))
private theorem c_25 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (638976) (794624) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨65,-164⟩ 3) (.leaf ⟨9,60⟩ ⟨0,0⟩ ⟨120,20⟩ 3)) (.splitX3 (.leaf ⟨96,20⟩ ⟨0,0⟩ ⟨87,-156⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨27,60⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨11,60⟩ ⟨0,0⟩ ⟨128,24⟩ 3)) (.splitX3 (.leaf ⟨27,60⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) .skip)))
private theorem c_26 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (638976) (811008) (16384) (8192) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (638976) (802816) (16384) (16384) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (622592) (802816) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 3) .skip) .skip)
private theorem c_29 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (622592) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (622592) (802816) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (802816) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨10,45⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨10,45⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨1,-160⟩ 3) (.leaf ⟨31,61⟩ ⟨0,0⟩ ⟨120,-28⟩ 3)) (.splitX3 (.leaf ⟨96,-12⟩ ⟨0,0⟩ ⟨7,-160⟩ 3) .skip)))
private theorem c_32 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (606208) (827392) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨9,62⟩ ⟨0,0⟩ ⟨114,-8⟩ 3) (.leaf ⟨13,64⟩ ⟨0,0⟩ ⟨128,-10⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨22,63⟩ ⟨0,0⟩ ⟨128,-18⟩ 3) (.leaf ⟨-7,64⟩ ⟨0,0⟩ ⟨128,40⟩ 3)) .skip))
private theorem c_33 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (606208) (843776) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (606208) (835584) (16384) (16384) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨11,31⟩ ⟨0,0⟩ ⟨64,-6⟩ 5) .skip) (.leaf ⟨23,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨6,28⟩ ⟨0,0⟩ ⟨66,-3⟩ 4))
private theorem c_35 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (638976) (835584) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (622592) (835584) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (622592) (835584) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (622592) (835584) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨17,61⟩ ⟨0,0⟩ ⟨112,-6⟩ 3) (.leaf ⟨29,61⟩ ⟨0,0⟩ ⟨128,-16⟩ 3)) (.splitX3 (.leaf ⟨27,61⟩ ⟨0,0⟩ ⟨112,-30⟩ 3) (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨112,-24⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨80,10⟩ ⟨0,0⟩ ⟨45,-143⟩ 3) (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,-2⟩ 3)) (.splitX3 (.leaf ⟨27,62⟩ ⟨0,0⟩ ⟨120,-32⟩ 3) (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3))))
private theorem c_39 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (606208) (827392) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨10,63⟩ ⟨0,0⟩ ⟨130,-2⟩ 3) (.leaf ⟨13,65⟩ ⟨0,0⟩ ⟨144,-12⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨5,16⟩ ⟨0,0⟩ ⟨36,-4⟩ 3) (.leaf ⟨8,55⟩ ⟨0,0⟩ ⟨128,-4⟩ 3)) (.splitX3 (.leaf ⟨12,32⟩ ⟨0,0⟩ ⟨72,-11⟩ 3) .skip)))
private theorem c_40 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (606208) (843776) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (606208) (835584) (16384) (16384) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨23,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨12,41⟩ ⟨0,0⟩ ⟨112,0⟩ 4))
private theorem c_42 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (638976) (835584) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (622592) (835584) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (622592) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (622592) (835584) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_38 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (835584) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitY3 t_31 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (819200) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_31 c_46
private def t_48 : TwoVarTree := .splitX3 t_16 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (589824) (819200) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_16 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (589824) (819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (589824) (819200) (65536) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,112⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨28,93⟩ ⟨0,0⟩ ⟨128,-12⟩ 4)) (.splitY3 (.leaf ⟨31,82⟩ ⟨0,1⟩ ⟨218,2⟩ 3) (.leaf ⟨5,45⟩ ⟨0,0⟩ ⟨64,0⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨14,-2⟩ ⟨0,0⟩ ⟨1,-16⟩ 3) (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨-3,-144⟩ 4)) (.splitY3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨32,-143⟩ 4) (.leaf ⟨6,45⟩ ⟨0,0⟩ ⟨64,0⟩ 8))))
private theorem c_51 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (557056) (802816) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,48⟩ ⟨0,0⟩ ⟨64,-10⟩ 3) (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨17,-68⟩ 5)) (.splitY3 (.leaf ⟨96,-6⟩ ⟨0,0⟩ ⟨4,-143⟩ 6) (.splitY2 (.leaf ⟨5,46⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨7,21⟩ ⟨1,0⟩ ⟨126,0⟩ 3) (.leaf ⟨5,12⟩ ⟨1,0⟩ ⟨116,0⟩ 4)) (.splitX3 (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨136,0⟩ 5))))))
private theorem c_52 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (557056) (802816) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,112⟩ ⟨0,0⟩ ⟨144,8⟩ 3) (.leaf ⟨13,87⟩ ⟨0,0⟩ ⟨128,4⟩ 6)) (.splitY3 (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨-5,-143⟩ 6) (.leaf ⟨3,23⟩ ⟨0,0⟩ ⟨32,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (557056) (802816) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (557056) (802816) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (802816) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 6) (.leaf ⟨13,59⟩ ⟨0,1⟩ ⟨218,26⟩ 3))
private theorem c_56 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (540672) (835584) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨14,59⟩ ⟨0,1⟩ ⟨218,38⟩ 2) (.leaf ⟨20,15⟩ ⟨1,0⟩ ⟨152,-72⟩ 3)) (.splitX3 (.leaf ⟨48,-8⟩ ⟨0,0⟩ ⟨-5,-80⟩ 3) (.leaf ⟨15,31⟩ ⟨0,0⟩ ⟨60,-20⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨22,59⟩ ⟨0,1⟩ ⟨218,6⟩ 2) (.leaf ⟨8,20⟩ ⟨1,0⟩ ⟨132,-8⟩ 5)) (.splitX3 (.leaf ⟨23,60⟩ ⟨0,1⟩ ⟨218,24⟩ 2) (.leaf ⟨11,16⟩ ⟨1,0⟩ ⟨146,-16⟩ 6))))
private theorem c_57 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (573440) (827392) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨10,14⟩ ⟨1,0⟩ ⟨136,-24⟩ 5)) (.splitX3 (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨7,65⟩ ⟨0,0⟩ ⟨136,10⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨6,21⟩ ⟨1,0⟩ ⟨126,0⟩ 4) (.leaf ⟨-7,33⟩ ⟨0,0⟩ ⟨68,36⟩ 4)) (.splitX3 (.leaf ⟨8,11⟩ ⟨1,0⟩ ⟨140,-16⟩ 4) (.leaf ⟨-7,33⟩ ⟨0,0⟩ ⟨68,32⟩ 3))))
private theorem c_58 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (573440) (843776) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (573440) (835584) (16384) (16384) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (557056) (835584) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 5) (.splitY2 (.leaf ⟨22,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨7,11⟩ ⟨1,0⟩ ⟨128,-4⟩ 5) (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨112,-18⟩ 3)) .skip))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,79⟩ ⟨0,0⟩ ⟨128,10⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨22,71⟩ ⟨0,0⟩ ⟨136,-6⟩ 3) (.leaf ⟨17,19⟩ ⟨1,0⟩ ⟨168,-24⟩ 4)) .skip)) .skip))
private theorem c_61 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (557056) (835584) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (557056) (835584) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨16,51⟩ ⟨0,1⟩ ⟨204,28⟩ 5) (.leaf ⟨13,58⟩ ⟨0,1⟩ ⟨218,6⟩ 4))
private theorem c_63 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (540672) (835584) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨8,21⟩ ⟨1,0⟩ ⟨134,-8⟩ 3) (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨132,14⟩ 3)) (.splitX3 (.leaf ⟨6,11⟩ ⟨1,0⟩ ⟨124,0⟩ 6) (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨138,0⟩ 6))) (.splitX2 (.splitX3 (.leaf ⟨4,7⟩ ⟨1,0⟩ ⟨116,0⟩ 4) (.leaf ⟨5,9⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨132,0⟩ 4) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨148,-4⟩ 3))))
private theorem c_64 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (573440) (827392) (16384) (8192) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,3⟩ ⟨1,0⟩ ⟨112,0⟩ 5) (.leaf ⟨5,11⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨134,0⟩ 4) (.leaf ⟨15,53⟩ ⟨0,0⟩ ⟨128,-8⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨136,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 4) (.leaf ⟨10,12⟩ ⟨1,0⟩ ⟨170,-18⟩ 3))))
private theorem c_65 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (573440) (843776) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (573440) (835584) (16384) (16384) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_63 t_66
private theorem c_67 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (557056) (835584) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨10,73⟩ ⟨0,0⟩ ⟨112,-14⟩ 8) (.leaf ⟨33,61⟩ ⟨0,1⟩ ⟨218,-4⟩ 4)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨140,0⟩ 3) (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨144,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨168,-8⟩ 3) (.leaf ⟨7,12⟩ ⟨1,0⟩ ⟨168,-8⟩ 3)) .skip)))
private theorem c_68 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (540672) (835584) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,20⟩ ⟨1,0⟩ ⟨168,-24⟩ 3) (.leaf ⟨9,12⟩ ⟨1,0⟩ ⟨160,-8⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨154,0⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨162,0⟩ 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨154,0⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨5,12⟩ ⟨1,0⟩ ⟨144,16⟩ 4) (.leaf ⟨6,10⟩ ⟨1,0⟩ ⟨152,16⟩ 4)) .skip)))
private theorem c_69 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (573440) (835584) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (557056) (835584) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (557056) (835584) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitY2 t_62 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (835584) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_62 c_71
private def t_73 : TwoVarTree := .splitY3 t_55 t_72
private theorem c_73 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (819200) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_55 c_72
private def t_74 : TwoVarTree := (.splitY3 (.leaf ⟨29,87⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨32,59⟩ ⟨0,1⟩ ⟨218,2⟩ 2) (.splitX3 (.leaf ⟨-7,30⟩ ⟨0,0⟩ ⟨48,20⟩ 2) (.leaf ⟨48,10⟩ ⟨0,0⟩ ⟨44,-79⟩ 3))) (.splitX2 (.leaf ⟨16,51⟩ ⟨0,1⟩ ⟨218,58⟩ 3) (.splitX3 (.leaf ⟨21,30⟩ ⟨0,0⟩ ⟨64,-18⟩ 2) (.leaf ⟨12,34⟩ ⟨1,0⟩ ⟨140,-4⟩ 4)))))
private theorem c_74 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (606208) (802816) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨48,8⟩ ⟨0,0⟩ ⟨40,-79⟩ 3) (.leaf ⟨80,-8⟩ ⟨0,0⟩ ⟨53,-156⟩ 3)) (.splitX3 (.leaf ⟨96,12⟩ ⟨0,0⟩ ⟨80,-157⟩ 3) (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨63,-148⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨80,6⟩ ⟨0,0⟩ ⟨59,-142⟩ 3) (.leaf ⟨14,26⟩ ⟨1,0⟩ ⟨136,-16⟩ 4)) (.splitX3 (.leaf ⟨17,24⟩ ⟨1,0⟩ ⟨140,-24⟩ 4) (.leaf ⟨24,17⟩ ⟨1,0⟩ ⟨160,-48⟩ 3))))
private theorem c_75 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (638976) (794624) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,-14⟩ 3) (.leaf ⟨13,30⟩ ⟨1,0⟩ ⟨138,-16⟩ 6)) (.splitX3 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) (.leaf ⟨9,50⟩ ⟨0,0⟩ ⟨112,20⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨12,12⟩ ⟨1,0⟩ ⟨122,-20⟩ 4) (.leaf ⟨18,13⟩ ⟨1,0⟩ ⟨148,-42⟩ 3)) (.splitX3 (.leaf ⟨9,61⟩ ⟨0,0⟩ ⟨128,24⟩ 3) (.leaf ⟨16,13⟩ ⟨1,0⟩ ⟨146,-24⟩ 5))))
private theorem c_76 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (638976) (811008) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (638976) (802816) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (622592) (802816) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨31,87⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨25,-159⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨15,18⟩ ⟨1,0⟩ ⟨128,-12⟩ 5) .skip) .skip))) .skip)
private theorem c_79 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (622592) (802816) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (622592) (802816) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.leaf ⟨35,58⟩ ⟨0,1⟩ ⟨218,-4⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨16,44⟩ ⟨0,1⟩ ⟨218,62⟩ 3) (.splitX3 (.leaf ⟨8,21⟩ ⟨1,0⟩ ⟨126,-2⟩ 4) (.leaf ⟨10,19⟩ ⟨1,0⟩ ⟨128,-4⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨7,24⟩ ⟨1,0⟩ ⟨144,0⟩ 3) (.leaf ⟨9,16⟩ ⟨1,0⟩ ⟨136,-10⟩ 3)) (.splitX3 (.leaf ⟨7,16⟩ ⟨1,0⟩ ⟨132,0⟩ 3) (.leaf ⟨8,15⟩ ⟨1,0⟩ ⟨132,0⟩ 3)))))
private theorem c_81 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (606208) (802816) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨16,13⟩ ⟨1,0⟩ ⟨144,-32⟩ 3)) (.splitX3 (.leaf ⟨19,19⟩ ⟨1,0⟩ ⟨156,-36⟩ 3) (.leaf ⟨17,15⟩ ⟨1,0⟩ ⟨148,-20⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨10,22⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨10,11⟩ ⟨1,0⟩ ⟨120,0⟩ 6)) (.splitX3 (.leaf ⟨19,20⟩ ⟨1,0⟩ ⟨178,-48⟩ 3) (.leaf ⟨12,15⟩ ⟨1,0⟩ ⟨138,0⟩ 4))))
private theorem c_82 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (794624) (16384) (8192) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨9,6⟩ ⟨1,0⟩ ⟨152,-48⟩ 3) (.leaf ⟨18,15⟩ ⟨1,0⟩ ⟨164,-44⟩ 3)) (.splitX3 (.leaf ⟨10,14⟩ ⟨1,0⟩ ⟨144,-16⟩ 3) (.leaf ⟨18,19⟩ ⟨1,0⟩ ⟨176,-36⟩ 3))) (.splitX2 (.leaf ⟨19,13⟩ ⟨1,0⟩ ⟨170,-56⟩ 6) (.splitX3 (.leaf ⟨16,19⟩ ⟨1,0⟩ ⟨176,-30⟩ 3) (.leaf ⟨9,12⟩ ⟨1,0⟩ ⟨144,0⟩ 4))))
private theorem c_83 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (811008) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (802816) (16384) (16384) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX3 t_81 t_84
private theorem c_85 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (622592) (802816) (32768) (16384) t_85 = true := combine_splitX3 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨21,-79⟩ 7) .skip) (.splitX2 (.splitX3 (.leaf ⟨14,31⟩ ⟨1,0⟩ ⟨160,-8⟩ 3) (.leaf ⟨14,23⟩ ⟨1,0⟩ ⟨148,-4⟩ 3)) (.splitX3 (.leaf ⟨14,24⟩ ⟨1,0⟩ ⟨152,0⟩ 3) .skip))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨11,23⟩ ⟨1,0⟩ ⟨136,0⟩ 4) (.leaf ⟨13,15⟩ ⟨1,0⟩ ⟨146,-12⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,20⟩ ⟨1,0⟩ ⟨150,0⟩ 3) (.leaf ⟨10,16⟩ ⟨1,0⟩ ⟨148,0⟩ 3)) .skip)))
private theorem c_86 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (606208) (802816) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨26,59⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨16,20⟩ ⟨1,0⟩ ⟨156,-8⟩ 3) (.leaf ⟨15,21⟩ ⟨1,0⟩ ⟨160,0⟩ 4)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨14,19⟩ ⟨1,0⟩ ⟨164,-4⟩ 3) .skip) .skip)))
private theorem c_87 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (638976) (802816) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (622592) (802816) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (622592) (802816) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitY2 t_80 t_89
private theorem c_90 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (802816) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_80 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,62⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨68,0⟩ 3)) (.splitX3 (.leaf ⟨21,62⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨64,-12⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨8,15⟩ ⟨1,0⟩ ⟨120,-10⟩ 5) (.leaf ⟨6,7⟩ ⟨1,0⟩ ⟨128,-24⟩ 4)) (.splitX3 (.leaf ⟨9,23⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨9,23⟩ ⟨1,0⟩ ⟨128,0⟩ 5))))
private theorem c_91 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (606208) (827392) (16384) (8192) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨10,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨11,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨5,55⟩ ⟨0,0⟩ ⟨130,4⟩ 3) (.leaf ⟨5,12⟩ ⟨1,0⟩ ⟨138,-4⟩ 4)) (.splitX3 (.leaf ⟨-1,55⟩ ⟨0,0⟩ ⟨128,26⟩ 4) (.leaf ⟨5,9⟩ ⟨1,0⟩ ⟨132,0⟩ 4))))
private theorem c_92 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (606208) (843776) (16384) (8192) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (606208) (835584) (16384) (16384) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,55⟩ ⟨0,0⟩ ⟨136,8⟩ 5) (.leaf ⟨14,55⟩ ⟨0,0⟩ ⟨134,8⟩ 5)) (.splitX2 (.leaf ⟨14,43⟩ ⟨0,0⟩ ⟨116,0⟩ 5) (.leaf ⟨14,55⟩ ⟨0,0⟩ ⟨142,6⟩ 5))) (.leaf ⟨13,41⟩ ⟨0,0⟩ ⟨128,0⟩ 4))
private theorem c_94 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (638976) (835584) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (622592) (835584) (32768) (16384) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (622592) (835584) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (622592) (835584) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨116,0⟩ 4) (.leaf ⟨5,11⟩ ⟨1,0⟩ ⟨112,0⟩ 4)) (.splitX3 (.leaf ⟨4,14⟩ ⟨1,0⟩ ⟨134,0⟩ 4) (.leaf ⟨5,13⟩ ⟨1,0⟩ ⟨130,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨6,8⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨5,8⟩ ⟨1,0⟩ ⟨158,-16⟩ 3)) (.splitX3 (.leaf ⟨12,12⟩ ⟨1,0⟩ ⟨170,-16⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨152,-4⟩ 3))))
private theorem c_98 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (606208) (827392) (16384) (8192) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,10⟩ ⟨1,0⟩ ⟨136,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 4)) (.splitX3 (.leaf ⟨5,56⟩ ⟨0,0⟩ ⟨140,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨158,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨158,0⟩ 3)) (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨152,12⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨190,0⟩ 3))))
private theorem c_99 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (606208) (843776) (16384) (8192) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (606208) (835584) (16384) (16384) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨14,39⟩ ⟨0,0⟩ ⟨108,-12⟩ 6) (.leaf ⟨14,39⟩ ⟨0,0⟩ ⟨116,-10⟩ 7)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))
private theorem c_101 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (835584) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (622592) (835584) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨8,20⟩ ⟨1,0⟩ ⟨158,0⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,20⟩ ⟨1,0⟩ ⟨186,-2⟩ 3) .skip) .skip)) .skip) .skip)
private theorem c_103 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (622592) (835584) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (622592) (835584) (32768) (16384) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_97 t_104
private theorem c_105 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (835584) (32768) (16384) t_105 = true := combine_splitY2 (by decide) c_97 c_104
private def t_106 : TwoVarTree := .splitY3 t_90 t_105
private theorem c_106 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (819200) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_90 c_105
private def t_107 : TwoVarTree := .splitX3 t_73 t_106
private theorem c_107 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (589824) (819200) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_73 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨110,-16⟩ ⟨0,0⟩ ⟨7,-140⟩ 3) .skip) .skip) .skip)) .skip) .skip)
private theorem c_108 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (589824) (819200) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (589824) (819200) (65536) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY2 t_50 t_109
private theorem c_110 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (819200) (65536) (32768) t_110 = true := combine_splitY2 (by decide) c_50 c_109

def s3_tree_43 : TwoVarTree := t_110
theorem s3_cert_43 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (819200) (65536) (32768) s3_tree_43 = true := c_110

end DualSmale
