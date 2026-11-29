import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-1032192) (16384) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,-8⟩ ⟨-7,-152⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,-16⟩ ⟨-9,-160⟩ ⟨0,0⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-1032192) (16384) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨22,87⟩ ⟨128,-12⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,11⟩ ⟨16,1⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-8⟩ ⟨-3,-72⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-5,83⟩ ⟨124,20⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨19,59⟩ ⟨218,26⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨19,55⟩ ⟨218,34⟩ ⟨0,1⟩ 2)))) (.leaf ⟨1,45⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_2 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-1032192) (16384) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-1032192) (16384) (16384) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (16384) (16384) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,121⟩ ⟨128,2⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨48,82⟩ ⟨194,-16⟩ ⟨0,1⟩ 4) (.leaf ⟨120,-10⟩ ⟨9,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨108,-4⟩ ⟨7,-128⟩ ⟨0,0⟩ 7))) (.splitX2 (.splitY2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨48,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,24⟩ ⟨32,0⟩ ⟨0,0⟩ 6)))
private theorem c_5 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (16384) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (16384) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-1032192) (49152) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,-8⟩ ⟨-5,-160⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨48,-6⟩ ⟨-1,-72⟩ ⟨0,0⟩ 6)))))
private theorem c_8 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-1032192) (49152) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨48,-5⟩ ⟨0,-76⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨96,-26⟩ ⟨-19,-160⟩ ⟨0,0⟩ 3))))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-9,91⟩ ⟨140,44⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-5,91⟩ ⟨144,34⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨15,59⟩ ⟨218,34⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨19,59⟩ ⟨218,22⟩ ⟨0,1⟩ 2)))) (.splitY2 (.leaf ⟨3,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨21,61⟩ ⟨118,-20⟩ ⟨0,0⟩ 4))))
private theorem c_9 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-1032192) (49152) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-1032192) (49152) (16384) (16384) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (49152) (16384) (16384) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨116,-2⟩ ⟨1,-128⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨126,-6⟩ ⟨9,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨15,113⟩ ⟨128,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨27,79⟩ ⟨218,2⟩ ⟨0,1⟩ 6) (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,97⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_12 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (49152) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (49152) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (32768) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨136,14⟩ ⟨40,-111⟩ ⟨0,0⟩ 3) (.leaf ⟨65,-6⟩ ⟨10,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨110,-16⟩ ⟨13,-127⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨114,-24⟩ ⟨1,-152⟩ ⟨0,0⟩ 4) (.leaf ⟨24,81⟩ ⟨136,-8⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-950272) (32768) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (32768) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨15,87⟩ ⟨144,8⟩ ⟨0,0⟩ 4))))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,43⟩ ⟨64,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-5,91⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨6,75⟩ ⟨128,18⟩ ⟨0,0⟩ 4))) (.leaf ⟨19,53⟩ ⟨218,16⟩ ⟨0,1⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨2,75⟩ ⟨130,2⟩ ⟨0,0⟩ 6) (.leaf ⟨2,75⟩ ⟨134,8⟩ ⟨0,0⟩ 6)) (.leaf ⟨25,62⟩ ⟨128,-26⟩ ⟨0,0⟩ 4))))))
private theorem c_17 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (81920) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-7,120⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨112,26⟩ ⟨44,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨25,75⟩ ⟨218,22⟩ ⟨0,1⟩ 4)))
private theorem c_18 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-999424) (81920) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨14,107⟩ ⟨128,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨13,67⟩ ⟨218,46⟩ ⟨0,1⟩ 3)) (.splitX2 (.leaf ⟨14,-2⟩ ⟨-1,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨4,45⟩ ⟨72,8⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨5,92⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨23,62⟩ ⟨128,-2⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-999424) (81920) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (81920) (16384) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (81920) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,87⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨15,52⟩ ⟨218,30⟩ ⟨0,1⟩ 5))))
private theorem c_22 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (114688) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,107⟩ ⟨132,-12⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitX2 .skip (.leaf ⟨7,30⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨21,73⟩ ⟨216,22⟩ ⟨0,1⟩ 3) (.leaf ⟨44,-6⟩ ⟨1,-64⟩ ⟨0,0⟩ 4))))
private theorem c_23 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-999424) (114688) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨112,-8⟩ ⟨-5,-136⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨20,64⟩ ⟨208,16⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨8,67⟩ ⟨212,48⟩ ⟨0,1⟩ 3) (.leaf ⟨11,84⟩ ⟨128,10⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨48,-8⟩ ⟨-5,-72⟩ ⟨0,0⟩ 5) (.leaf ⟨8,45⟩ ⟨76,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨5,92⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨23,62⟩ ⟨128,-16⟩ ⟨0,0⟩ 5)))
private theorem c_24 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-999424) (114688) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (114688) (16384) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (114688) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (98304) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨7,133⟩ ⟨128,16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,112⟩ ⟨128,20⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨12,47⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨24,65⟩ ⟨128,-10⟩ ⟨0,0⟩ 4)))
private theorem c_28 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-950272) (98304) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (98304) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_16 t_29
private theorem c_30 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (65536) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_16 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨112,8⟩ ⟨48,-143⟩ ⟨0,0⟩ 4)))) (.leaf ⟨112,-20⟩ ⟨11,-143⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨34,-143⟩ ⟨0,0⟩ 4)))
private theorem c_31 : checkTwoVarTree true (606208) (794624) (16384) (8192) (-1015808) (32768) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨17,62⟩ ⟨208,30⟩ ⟨0,1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨100,-12⟩ ⟨12,-143⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨96,-16⟩ ⟨12,-143⟩ ⟨0,0⟩ 2))) (.leaf ⟨9,42⟩ ⟨64,-6⟩ ⟨0,0⟩ 4))) (.leaf ⟨96,-20⟩ ⟨7,-143⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (16384) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨19,57⟩ ⟨206,36⟩ ⟨0,1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,-8⟩ ⟨25,-143⟩ ⟨0,0⟩ 2)) (.leaf ⟨14,41⟩ ⟨64,-10⟩ ⟨0,0⟩ 6)) (.leaf ⟨2,77⟩ ⟨120,18⟩ ⟨0,0⟩ 4))) (.leaf ⟨96,0⟩ ⟨28,-143⟩ ⟨0,0⟩ 3))
private theorem c_33 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (49152) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (32768) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-1015808) (32768) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨48,8⟩ ⟨29,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-4⟩ ⟨33,-141⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 .skip (.leaf ⟨104,10⟩ ⟨55,-142⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,89⟩ ⟨136,4⟩ ⟨0,0⟩ 4))) (.leaf ⟨13,74⟩ ⟨120,6⟩ ⟨0,0⟩ 5)) (.leaf ⟨28,75⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_36 : checkTwoVarTree true (638976) (794624) (16384) (8192) (-1015808) (16384) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,8⟩ ⟨55,-134⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-9,90⟩ ⟨128,52⟩ ⟨0,0⟩ 3))) (.leaf ⟨19,41⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,75⟩ ⟨128,8⟩ ⟨0,0⟩ 6)) (.leaf ⟨7,19⟩ ⟨34,0⟩ ⟨0,0⟩ 3))
private theorem c_37 : checkTwoVarTree true (638976) (794624) (16384) (8192) (-1015808) (49152) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (638976) (794624) (16384) (8192) (-1015808) (32768) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨38,57⟩ ⟨218,4⟩ ⟨0,1⟩ 3) (.leaf ⟨27,59⟩ ⟨120,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,12⟩ ⟨79,-158⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨30,61⟩ ⟨218,18⟩ ⟨0,1⟩ 2) (.leaf ⟨27,60⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,14⟩ ⟨54,-79⟩ ⟨0,0⟩ 2)))
private theorem c_39 : checkTwoVarTree true (638976) (811008) (16384) (8192) (-1015808) (32768) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-1015808) (32768) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (32768) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 3)
private theorem c_42 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (32768) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (32768) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨26,65⟩ ⟨218,48⟩ ⟨0,1⟩ 3) (.leaf ⟨96,0⟩ ⟨39,-142⟩ ⟨0,0⟩ 3))))
private theorem c_44 : checkTwoVarTree true (606208) (794624) (16384) (8192) (-1015808) (98304) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨96,4⟩ ⟨28,-143⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-11,86⟩ ⟨128,42⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨14,41⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-15,43⟩ ⟨64,40⟩ ⟨0,0⟩ 4))) (.leaf ⟨88,-16⟩ ⟨8,-143⟩ ⟨0,0⟩ 4))
private theorem c_45 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (81920) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨28,83⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨28,83⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨33,59⟩ ⟨218,-8⟩ ⟨0,1⟩ 2))) (.leaf ⟨96,-8⟩ ⟨25,-159⟩ ⟨0,0⟩ 5))
private theorem c_46 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (114688) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (98304) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-1015808) (98304) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨56,10⟩ ⟨42,-79⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨56,12⟩ ⟨46,-79⟩ ⟨0,0⟩ 3))) (.leaf ⟨22,67⟩ ⟨112,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨12,38⟩ ⟨70,-5⟩ ⟨0,0⟩ 6)) (.leaf ⟨96,4⟩ ⟨61,-157⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨16,59⟩ ⟨218,58⟩ ⟨0,1⟩ 3)) (.leaf ⟨36,61⟩ ⟨128,-32⟩ ⟨0,0⟩ 6)) (.leaf ⟨96,16⟩ ⟨85,-157⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree true (638976) (794624) (16384) (8192) (-1015808) (98304) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨27,60⟩ ⟨218,24⟩ ⟨0,1⟩ 2) (.leaf ⟨22,59⟩ ⟨114,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,60⟩ ⟨120,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,40⟩ ⟨84,-2⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨11,29⟩ ⟨58,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨11,60⟩ ⟨128,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,32⟩ ⟨72,-6⟩ ⟨0,0⟩ 3)))
private theorem c_50 : checkTwoVarTree true (638976) (811008) (16384) (8192) (-1015808) (98304) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-1015808) (98304) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (98304) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨50,-6⟩ ⟨8,-79⟩ ⟨0,0⟩ 3) (.leaf ⟨13,67⟩ ⟨136,12⟩ ⟨0,0⟩ 2))
private theorem c_53 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (98304) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (98304) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_43 t_54
private theorem c_55 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (65536) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_43 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,21⟩ ⟨32,-1⟩ ⟨0,0⟩ 8) (.leaf ⟨9,44⟩ ⟨72,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨31,57⟩ ⟨218,12⟩ ⟨0,1⟩ 2)) (.leaf ⟨96,8⟩ ⟨45,-159⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨15,87⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨31,59⟩ ⟨112,-34⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,12⟩ ⟨51,-167⟩ ⟨0,0⟩ 3)))
private theorem c_56 : checkTwoVarTree true (606208) (827392) (16384) (8192) (-1015808) (32768) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨19,77⟩ ⟨144,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨13,64⟩ ⟨128,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,53⟩ ⟨116,4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨9,62⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-7,64⟩ ⟨128,40⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,13⟩ ⟨176,-50⟩ ⟨1,0⟩ 4)))
private theorem c_57 : checkTwoVarTree true (606208) (843776) (16384) (8192) (-1015808) (32768) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (606208) (835584) (16384) (16384) (-1015808) (32768) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨11,31⟩ ⟨64,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨80,8⟩ ⟨69,-158⟩ ⟨0,0⟩ 2)) (.leaf ⟨23,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨14,45⟩ ⟨110,-4⟩ ⟨0,0⟩ 4))
private theorem c_59 : checkTwoVarTree true (638976) (835584) (16384) (16384) (-1015808) (32768) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-1015808) (32768) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.leaf ⟨80,0⟩ ⟨50,-159⟩ ⟨0,0⟩ 2) (.leaf ⟨16,45⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_61 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-950272) (32768) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (32768) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨29,59⟩ ⟨218,2⟩ ⟨0,1⟩ 3) (.leaf ⟨80,-4⟩ ⟨22,-151⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨29,55⟩ ⟨218,0⟩ ⟨0,1⟩ 3) (.leaf ⟨80,12⟩ ⟨55,-151⟩ ⟨0,0⟩ 3)))
private theorem c_63 : checkTwoVarTree true (606208) (827392) (16384) (8192) (-1015808) (98304) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,65⟩ ⟨144,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,21⟩ ⟨48,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨16,63⟩ ⟨136,-22⟩ ⟨0,0⟩ 4) (.leaf ⟨8,55⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨168,-16⟩ ⟨1,0⟩ 5)))
private theorem c_64 : checkTwoVarTree true (606208) (843776) (16384) (8192) (-1015808) (98304) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (606208) (835584) (16384) (16384) (-1015808) (98304) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.leaf ⟨23,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,41⟩ ⟨112,0⟩ ⟨0,0⟩ 4))
private theorem c_66 : checkTwoVarTree true (638976) (835584) (16384) (16384) (-1015808) (98304) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-1015808) (98304) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.leaf ⟨19,41⟩ ⟨112,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨9,41⟩ ⟨130,24⟩ ⟨0,0⟩ 2))
private theorem c_68 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-950272) (98304) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (98304) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_62 t_69
private theorem c_70 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (65536) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_62 c_69
private def t_71 : TwoVarTree := .splitY2 t_55 t_70
private theorem c_71 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-983040) (65536) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_55 c_70
private def t_72 : TwoVarTree := .splitX2 t_30 t_71
private theorem c_72 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-983040) (65536) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_30 c_71
private def t_73 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_73 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-851968) (65536) (65536) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (65536) (131072) (65536) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨20,41⟩ ⟨216,22⟩ ⟨0,1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨9,30⟩ ⟨60,-10⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨11,15⟩ ⟨130,-26⟩ ⟨1,0⟩ 3))) (.leaf ⟨-9,63⟩ ⟨128,52⟩ ⟨0,0⟩ 4))))))
private theorem c_75 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (147456) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,64⟩ ⟨198,62⟩ ⟨0,1⟩ 3))) (.splitX2 (.leaf ⟨21,64⟩ ⟨204,26⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨98,-22⟩ ⟨-9,-144⟩ ⟨0,0⟩ 4) (.leaf ⟨50,-14⟩ ⟨-13,-80⟩ ⟨0,0⟩ 3)))))
private theorem c_76 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-999424) (147456) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨6,61⟩ ⟨196,40⟩ ⟨0,1⟩ 4) (.splitY2 (.leaf ⟨4,75⟩ ⟨218,30⟩ ⟨0,1⟩ 3) (.leaf ⟨11,84⟩ ⟨128,-8⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨18,83⟩ ⟨128,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨12,87⟩ ⟨144,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,29⟩ ⟨48,-6⟩ ⟨0,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-999424) (147456) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨25,0⟩ ⟨4,-45⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨17,14⟩ ⟨152,-48⟩ ⟨1,0⟩ 4) (.leaf ⟨7,11⟩ ⟨136,-8⟩ ⟨1,0⟩ 7)))
private theorem c_78 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-999424) (147456) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-999424) (147456) (16384) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (147456) (16384) (16384) t_80 = true := combine_splitY2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitX3 t_75 t_80
private theorem c_81 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (147456) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨18,61⟩ ⟨128,-20⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨8,6⟩ ⟨140,-40⟩ ⟨1,0⟩ 3))))))
private theorem c_82 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (180224) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨4,64⟩ ⟨200,54⟩ ⟨0,1⟩ 3) (.splitY2 (.leaf ⟨13,41⟩ ⟨64,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨12,43⟩ ⟨72,-6⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨4,85⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,73⟩ ⟨120,8⟩ ⟨0,0⟩ 3))))))
private theorem c_83 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-999424) (180224) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨7,57⟩ ⟨198,48⟩ ⟨0,1⟩ 3) (.splitY3 (.leaf ⟨3,43⟩ ⟨64,-8⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨18,61⟩ ⟨218,26⟩ ⟨0,1⟩ 2))))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,12⟩ ⟨124,-24⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨3,8⟩ ⟨98,0⟩ ⟨1,0⟩ 5))) (.splitY3 (.leaf ⟨4,71⟩ ⟨114,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨-12,43⟩ ⟨72,22⟩ ⟨0,0⟩ 7))) (.leaf ⟨16,57⟩ ⟨218,20⟩ ⟨0,1⟩ 3)))
private theorem c_84 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-999424) (180224) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,11⟩ ⟨16,0⟩ ⟨0,0⟩ 7) (.leaf ⟨7,38⟩ ⟨72,-4⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨5,15⟩ ⟨32,-2⟩ ⟨0,0⟩ 6) (.leaf ⟨-7,33⟩ ⟨68,34⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-999424) (180224) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-999424) (180224) (16384) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (180224) (16384) (16384) t_87 = true := combine_splitY2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitX3 t_82 t_87
private theorem c_88 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (180224) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitY3 t_81 t_88
private theorem c_89 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (163840) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨120,12⟩ ⟨19,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨110,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,-22⟩ ⟨9,-144⟩ ⟨0,0⟩ 2))) (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨13,68⟩ ⟨108,-4⟩ ⟨0,0⟩ 5)))
private theorem c_90 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (163840) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨10,89⟩ ⟨128,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨19,78⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨25,62⟩ ⟨124,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨7,20⟩ ⟨48,0⟩ ⟨0,0⟩ 3)))
private theorem c_91 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-950272) (163840) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-950272) (163840) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (163840) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨14,49⟩ ⟨218,14⟩ ⟨0,1⟩ 2))))))
private theorem c_94 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (212992) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,15⟩ ⟨114,-16⟩ ⟨1,0⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,44⟩ ⟨80,-10⟩ ⟨0,0⟩ 4))))))
private theorem c_95 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-999424) (212992) (16384) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨18,57⟩ ⟨218,26⟩ ⟨0,1⟩ 2)))) (.splitX2 (.splitY2 .skip (.leaf ⟨11,12⟩ ⟨120,-24⟩ ⟨1,0⟩ 4)) (.leaf ⟨16,57⟩ ⟨218,8⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨14,51⟩ ⟨216,34⟩ ⟨0,1⟩ 3))))
private theorem c_96 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-999424) (212992) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,85⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨8,22⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨11,46⟩ ⟨214,58⟩ ⟨0,1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨10,30⟩ ⟨144,-14⟩ ⟨1,0⟩ 4) (.leaf ⟨9,13⟩ ⟨120,-18⟩ ⟨1,0⟩ 4)) (.leaf ⟨10,22⟩ ⟨144,-10⟩ ⟨1,0⟩ 5)))
private theorem c_97 : checkTwoVarTree true (573440) (827392) (16384) (8192) (-999424) (212992) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨13,12⟩ ⟨136,-26⟩ ⟨1,0⟩ 4) (.leaf ⟨6,11⟩ ⟨124,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨3,49⟩ ⟨112,24⟩ ⟨0,0⟩ 5))
private theorem c_98 : checkTwoVarTree true (573440) (843776) (16384) (8192) (-999424) (212992) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-999424) (212992) (16384) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-999424) (212992) (16384) (16384) t_100 = true := combine_splitX2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitY2 t_95 t_100
private theorem c_101 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (212992) (16384) (16384) t_101 = true := combine_splitY2 (by decide) c_95 c_100
private def t_102 : TwoVarTree := .splitX3 t_94 t_101
private theorem c_102 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (212992) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_94 c_101
private def t_103 : TwoVarTree := .skip
private theorem c_103 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1032192) (245760) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨14,16⟩ ⟨128,-24⟩ ⟨1,0⟩ 5)))) .skip))
private theorem c_104 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-999424) (245760) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨16,55⟩ ⟨218,14⟩ ⟨0,1⟩ 2))) (.splitX2 .skip (.leaf ⟨16,40⟩ ⟨186,12⟩ ⟨0,1⟩ 4)))) (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨15,54⟩ ⟨210,14⟩ ⟨0,1⟩ 3)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨8,11⟩ ⟨132,-8⟩ ⟨1,0⟩ 3)))) (.leaf ⟨21,50⟩ ⟨216,0⟩ ⟨0,1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨10,13⟩ ⟨128,-12⟩ ⟨1,0⟩ 5) (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨10,12⟩ ⟨152,-14⟩ ⟨1,0⟩ 4))))
private theorem c_105 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-999424) (245760) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-999424) (245760) (16384) (16384) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX3 t_103 t_106
private theorem c_107 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (245760) (32768) (16384) t_107 = true := combine_splitX3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .splitY3 t_102 t_107
private theorem c_108 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-1015808) (229376) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_102 c_107
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,120⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨116,-16⟩ ⟨9,-144⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨56,1⟩ ⟨12,-71⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨9,80⟩ ⟨218,32⟩ ⟨0,1⟩ 6) (.leaf ⟨18,25⟩ ⟨168,-16⟩ ⟨1,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨-2,77⟩ ⟨200,34⟩ ⟨0,1⟩ 3) (.leaf ⟨13,68⟩ ⟨208,28⟩ ⟨0,1⟩ 3)) (.leaf ⟨2,89⟩ ⟨130,12⟩ ⟨0,0⟩ 3))))
private theorem c_109 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-950272) (229376) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨31,75⟩ ⟨218,12⟩ ⟨0,1⟩ 3) (.leaf ⟨23,27⟩ ⟨188,-20⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨27,63⟩ ⟨196,16⟩ ⟨0,1⟩ 3) (.leaf ⟨19,83⟩ ⟨128,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨21,48⟩ ⟨82,-12⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨12,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨11,90⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,23⟩ ⟨190,16⟩ ⟨1,0⟩ 3))))
private theorem c_110 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-950272) (229376) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨25,88⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,20⟩ ⟨172,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨21,17⟩ ⟨150,-60⟩ ⟨1,0⟩ 4) (.leaf ⟨19,57⟩ ⟨218,30⟩ ⟨0,1⟩ 3)) (.leaf ⟨9,20⟩ ⟨172,16⟩ ⟨1,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (540672) (827392) (16384) (8192) (-950272) (229376) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.leaf ⟨15,62⟩ ⟨120,-8⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨7,13⟩ ⟨152,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨7,12⟩ ⟨164,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨202,40⟩ ⟨1,0⟩ 3)))
private theorem c_113 : checkTwoVarTree true (540672) (843776) (16384) (8192) (-950272) (229376) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,65⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨5,64⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨3,12⟩ ⟨190,40⟩ ⟨1,0⟩ 3))) (.leaf ⟨14,55⟩ ⟨136,4⟩ ⟨0,0⟩ 5))
private theorem c_115 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-950272) (229376) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY2 t_111 t_116
private theorem c_117 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_111 c_116
private def t_118 : TwoVarTree := .splitX3 t_108 t_117
private theorem c_118 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (229376) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_108 c_117
private def t_119 : TwoVarTree := .splitY3 t_93 t_118
private theorem c_119 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_93 c_118
private def t_120 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨26,77⟩ ⟨218,14⟩ ⟨0,1⟩ 3) (.leaf ⟨96,14⟩ ⟨63,-142⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨25,64⟩ ⟨218,26⟩ ⟨0,1⟩ 3) (.leaf ⟨33,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_120 : checkTwoVarTree true (606208) (794624) (16384) (8192) (-1015808) (163840) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,55⟩ ⟨218,72⟩ ⟨0,1⟩ 2))) (.splitX2 (.leaf ⟨104,4⟩ ⟨39,-167⟩ ⟨0,0⟩ 3) (.leaf ⟨48,10⟩ ⟨44,-79⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨18,53⟩ ⟨218,32⟩ ⟨0,1⟩ 3)) (.splitX2 (.leaf ⟨21,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨21,59⟩ ⟨120,-4⟩ ⟨0,0⟩ 3))))
private theorem c_121 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-1015808) (163840) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-1015808) (163840) (32768) (32768) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨25,54⟩ ⟨218,30⟩ ⟨0,1⟩ 3) (.leaf ⟨24,61⟩ ⟨128,-8⟩ ⟨0,0⟩ 7)) (.leaf ⟨80,4⟩ ⟨64,-141⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨27,56⟩ ⟨218,12⟩ ⟨0,1⟩ 3) (.splitX2 (.leaf ⟨96,8⟩ ⟨75,-165⟩ ⟨0,0⟩ 4) (.leaf ⟨21,16⟩ ⟨154,-38⟩ ⟨1,0⟩ 4))))
private theorem c_123 : checkTwoVarTree true (638976) (794624) (16384) (8192) (-1015808) (163840) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨22,59⟩ ⟨124,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨13,30⟩ ⟨138,-16⟩ ⟨1,0⟩ 6)) (.leaf ⟨8,63⟩ ⟨136,28⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨22,59⟩ ⟨128,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨18,13⟩ ⟨148,-42⟩ ⟨1,0⟩ 3)) (.leaf ⟨23,18⟩ ⟨186,-56⟩ ⟨1,0⟩ 4)))
private theorem c_124 : checkTwoVarTree true (638976) (811008) (16384) (8192) (-1015808) (163840) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-1015808) (163840) (32768) (32768) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX2 t_122 t_125
private theorem c_126 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (163840) (32768) (32768) t_126 = true := combine_splitX2 (by decide) c_122 c_125
private def t_127 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 3) (.leaf ⟨17,55⟩ ⟨128,2⟩ ⟨0,0⟩ 3))
private theorem c_127 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (163840) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (163840) (65536) (32768) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨17,58⟩ ⟨206,40⟩ ⟨0,1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-3,41⟩ ⟨64,24⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨7,28⟩ ⟨48,-6⟩ ⟨0,0⟩ 2))) (.leaf ⟨20,63⟩ ⟨218,28⟩ ⟨0,1⟩ 2)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨21,49⟩ ⟨216,32⟩ ⟨0,1⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨16,57⟩ ⟨218,42⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨16,52⟩ ⟨218,34⟩ ⟨0,1⟩ 6))))
private theorem c_129 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-1015808) (229376) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨8,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨13,28⟩ ⟨56,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨13,24⟩ ⟨136,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,21⟩ ⟨144,-16⟩ ⟨1,0⟩ 5))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨26,53⟩ ⟨218,14⟩ ⟨0,1⟩ 2) (.leaf ⟨25,69⟩ ⟨152,-4⟩ ⟨0,0⟩ 6)) (.leaf ⟨9,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_130 : checkTwoVarTree true (638976) (794624) (16384) (8192) (-1015808) (229376) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,38⟩ ⟨84,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨18,15⟩ ⟨164,-44⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,21⟩ ⟨168,-26⟩ ⟨1,0⟩ 8)) (.splitX3 (.leaf ⟨19,13⟩ ⟨170,-56⟩ ⟨1,0⟩ 6) (.splitX2 (.leaf ⟨20,19⟩ ⟨176,-52⟩ ⟨1,0⟩ 3) (.leaf ⟨9,12⟩ ⟨144,0⟩ ⟨1,0⟩ 4))))
private theorem c_131 : checkTwoVarTree true (638976) (811008) (16384) (8192) (-1015808) (229376) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-1015808) (229376) (32768) (32768) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitX2 t_129 t_132
private theorem c_133 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (229376) (32768) (32768) t_133 = true := combine_splitX2 (by decide) c_129 c_132
private def t_134 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨40,67⟩ ⟨136,-20⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨23,71⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,21⟩ ⟨148,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨16,24⟩ ⟨214,4⟩ ⟨1,0⟩ 3))) (.leaf ⟨20,63⟩ ⟨136,-2⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨17,62⟩ ⟨144,20⟩ ⟨0,0⟩ 4) (.leaf ⟨10,16⟩ ⟨200,16⟩ ⟨1,0⟩ 6)))
private theorem c_134 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitX3 t_133 t_134
private theorem c_135 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (229376) (65536) (32768) t_135 = true := combine_splitX3 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitY3 t_128 t_135
private theorem c_136 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (196608) (65536) (65536) t_136 = true := combine_splitY3 (by decide) c_128 c_135
private def t_137 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨27,51⟩ ⟨218,0⟩ ⟨0,1⟩ 2) (.leaf ⟨11,60⟩ ⟨114,-24⟩ ⟨0,0⟩ 5)) (.leaf ⟨15,61⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,32⟩ ⟨72,-8⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨10,51⟩ ⟨218,52⟩ ⟨0,1⟩ 2) (.leaf ⟨-5,62⟩ ⟨128,38⟩ ⟨0,0⟩ 4)) (.leaf ⟨14,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_137 : checkTwoVarTree true (606208) (827392) (16384) (8192) (-1015808) (163840) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨10,65⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨23,41⟩ ⟨118,-28⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨7,8⟩ ⟨144,-24⟩ ⟨1,0⟩ 5) (.leaf ⟨5,12⟩ ⟨138,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨7,41⟩ ⟨110,8⟩ ⟨0,0⟩ 4)))
private theorem c_138 : checkTwoVarTree true (606208) (843776) (16384) (8192) (-1015808) (163840) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (606208) (835584) (16384) (16384) (-1015808) (163840) (32768) (32768) t_139 = true := combine_splitY2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,55⟩ ⟨136,8⟩ ⟨0,0⟩ 5) (.leaf ⟨9,15⟩ ⟨148,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨14,43⟩ ⟨116,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,20⟩ ⟨56,-4⟩ ⟨0,0⟩ 3))) (.leaf ⟨13,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_140 : checkTwoVarTree true (638976) (835584) (16384) (16384) (-1015808) (163840) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-1015808) (163840) (32768) (32768) t_141 = true := combine_splitX2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitX2 (.leaf ⟨10,43⟩ ⟨112,2⟩ ⟨0,0⟩ 3) (.leaf ⟨8,41⟩ ⟨136,8⟩ ⟨0,0⟩ 2))
private theorem c_142 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-950272) (163840) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (163840) (65536) (32768) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,23⟩ ⟨130,0⟩ ⟨1,0⟩ 6)) (.splitX2 (.leaf ⟨13,14⟩ ⟨162,-36⟩ ⟨1,0⟩ 4) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.splitX3 (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨120,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨11,49⟩ ⟨218,50⟩ ⟨0,1⟩ 2) (.leaf ⟨6,12⟩ ⟨136,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨9,16⟩ ⟨138,0⟩ ⟨1,0⟩ 4))))
private theorem c_144 : checkTwoVarTree true (606208) (827392) (16384) (8192) (-1015808) (229376) (32768) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,7⟩ ⟨140,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨7,41⟩ ⟨112,4⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨6,10⟩ ⟨160,0⟩ ⟨1,0⟩ 3) (.leaf ⟨8,12⟩ ⟨190,0⟩ ⟨1,0⟩ 3))))
private theorem c_145 : checkTwoVarTree true (606208) (843776) (16384) (8192) (-1015808) (229376) (32768) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitY2 t_144 t_145
private theorem c_146 : checkTwoVarTree true (606208) (835584) (16384) (16384) (-1015808) (229376) (32768) (32768) t_146 = true := combine_splitY2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨14,39⟩ ⟨108,-12⟩ ⟨0,0⟩ 6) (.leaf ⟨14,39⟩ ⟨116,-10⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_147 : checkTwoVarTree true (638976) (835584) (16384) (16384) (-1015808) (229376) (32768) (32768) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitX2 t_146 t_147
private theorem c_148 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-1015808) (229376) (32768) (32768) t_148 = true := combine_splitX2 (by decide) c_146 c_147
private def t_149 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨10,57⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,12⟩ ⟨202,48⟩ ⟨1,0⟩ 4)) (.leaf ⟨5,20⟩ ⟨74,7⟩ ⟨0,0⟩ 3))
private theorem c_149 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-950272) (229376) (32768) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX3 t_148 t_149
private theorem c_150 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (229376) (65536) (32768) t_150 = true := combine_splitX3 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitY3 t_143 t_150
private theorem c_151 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (196608) (65536) (65536) t_151 = true := combine_splitY3 (by decide) c_143 c_150
private def t_152 : TwoVarTree := .splitY2 t_136 t_151
private theorem c_152 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_152 = true := combine_splitY2 (by decide) c_136 c_151
private def t_153 : TwoVarTree := .splitX2 t_119 t_152
private theorem c_153 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-983040) (196608) (65536) (65536) t_153 = true := combine_splitX2 (by decide) c_119 c_152
private def t_154 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨40,99⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨7,18⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨30,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨12,25⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_154 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitX3 t_153 t_154
private theorem c_155 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (196608) (131072) (65536) t_155 = true := combine_splitX3 (by decide) c_153 c_154
private def t_156 : TwoVarTree := .splitY3 t_74 t_155
private theorem c_156 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (131072) (131072) (131072) t_156 = true := combine_splitY3 (by decide) c_74 c_155

def s3_tree_229 : TwoVarTree := t_156
theorem s3_cert_229 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_229 = true := c_156

end DualSmale
