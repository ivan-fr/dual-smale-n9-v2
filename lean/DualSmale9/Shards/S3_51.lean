import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨94,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX2 (.leaf ⟨92,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨92,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 5))) (.leaf ⟨116,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))
private theorem c_0 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (16384) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨56,-24⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitY3 (.leaf ⟨88,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨58,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 7))) (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-1015808) (49152) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨54,2⟩ ⟨9,-19⟩ 4) (.splitY3 (.leaf ⟨88,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨124,-4⟩ ⟨16,-53⟩ 5))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨40,-11⟩ ⟨0,-16⟩ 4))) (.leaf ⟨0,0⟩ ⟨110,2⟩ ⟨10,-25⟩ 6))
private theorem c_2 : checkTwoVarTree true (-638976) (835584) (16384) (16384) (-1015808) (49152) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨88,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨22,-59⟩ 8) (.leaf ⟨0,0⟩ ⟨46,2⟩ ⟨7,-19⟩ 3))) (.leaf ⟨0,-1⟩ ⟨218,-36⟩ ⟨16,-57⟩ 4))
private theorem c_3 : checkTwoVarTree true (-606208) (827392) (16384) (8192) (-1032192) (49152) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨11,-39⟩ 7) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨12,-39⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨60,2⟩ ⟨6,-31⟩ 5) (.leaf ⟨44,-8⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨62,2⟩ ⟨7,-31⟩ 4) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨9,-40⟩ 3))))
private theorem c_4 : checkTwoVarTree true (-606208) (843776) (16384) (8192) (-1032192) (49152) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1032192) (49152) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.leaf ⟨108,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_6 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-999424) (49152) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (49152) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-1015808) (49152) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (49152) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitY3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (32768) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨96,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨94,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 7)) (.splitY3 (.leaf ⟨56,-18⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨104,22⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))))) (.leaf ⟨64,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))
private theorem c_11 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (16384) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-1032192) (49152) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨88,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨210,-52⟩ ⟨20,-43⟩ 3))) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,-4⟩ ⟨6,-61⟩ 4)) (.leaf ⟨96,22⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨116,-2⟩ ⟨8,-61⟩ 4)) (.leaf ⟨0,0⟩ ⟨146,-10⟩ ⟨10,-65⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,28⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨64,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))))
private theorem c_13 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1032192) (49152) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨102,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨96,18⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))
private theorem c_14 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-1032192) (49152) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-1032192) (49152) (16384) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1032192) (49152) (16384) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.leaf ⟨64,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)
private theorem c_17 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-999424) (49152) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (49152) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (32768) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitX2 t_10 t_19
private theorem c_20 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-1015808) (32768) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_21 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-950272) (32768) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-983040) (32768) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨54,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨124,-4⟩ ⟨0,0⟩ ⟨-1,2⟩ 5)) (.splitY3 (.leaf ⟨56,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨120,-20⟩ ⟨15,-62⟩ 5))))
private theorem c_23 : checkTwoVarTree true (-638976) (794624) (16384) (8192) (-1032192) (81920) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨35,-58⟩ 3) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨21,-37⟩ 3)) (.leaf ⟨0,0⟩ ⟨124,-4⟩ ⟨22,-51⟩ 4)) (.splitY3 (.leaf ⟨56,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨15,1⟩ ⟨4,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨61,-5⟩ ⟨10,-26⟩ 3))))
private theorem c_24 : checkTwoVarTree true (-638976) (811008) (16384) (8192) (-1032192) (81920) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1032192) (81920) (16384) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.leaf ⟨40,-6⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)
private theorem c_26 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-999424) (81920) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (81920) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨140,-4⟩ ⟨23,-63⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨24,-59⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨118,-12⟩ ⟨17,-61⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨116,-2⟩ ⟨19,-60⟩ 4))))
private theorem c_28 : checkTwoVarTree true (-638976) (794624) (16384) (8192) (-1032192) (114688) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨21,-65⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨35,80⟩ ⟨48,0⟩ 3) (.leaf ⟨0,0⟩ ⟨126,-16⟩ ⟨21,-51⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨11,27⟩ ⟨16,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨22,-51⟩ 3))))
private theorem c_29 : checkTwoVarTree true (-638976) (811008) (16384) (8192) (-1032192) (114688) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1032192) (114688) (16384) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.leaf ⟨60,-14⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_31 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-999424) (114688) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (114688) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_27 t_32
private theorem c_33 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (98304) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨218,-44⟩ ⟨26,-55⟩ 5) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨124,2⟩ ⟨28,-57⟩ 5))) (.splitY3 (.splitX3 .skip (.leaf ⟨60,-22⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨24,-55⟩ 3))))) (.leaf ⟨40,0⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨30,-57⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨63,7⟩ ⟨16,-28⟩ 4))) .skip)) (.leaf ⟨62,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_34 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (98304) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-1015808) (98304) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨23,0⟩ ⟨4,-8⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨124,-2⟩ ⟨17,-53⟩ 4) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨18,-53⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨40,-12⟩ ⟨1,-16⟩ 3))) (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨11,-24⟩ 5))
private theorem c_36 : checkTwoVarTree true (-638976) (835584) (16384) (16384) (-1015808) (81920) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨22,-37⟩ 3) (.leaf ⟨0,0⟩ ⟨45,7⟩ ⟨10,-18⟩ 4)) (.leaf ⟨0,0⟩ ⟨13,0⟩ ⟨2,-4⟩ 8)) (.leaf ⟨0,0⟩ ⟨59,-27⟩ ⟨0,-16⟩ 5))
private theorem c_37 : checkTwoVarTree true (-638976) (835584) (16384) (16384) (-1015808) (114688) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-638976) (835584) (16384) (16384) (-1015808) (98304) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨12,-29⟩ 5) (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨15,-38⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨25,-58⟩ 4) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨13,-31⟩ 3))) (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨20,-57⟩ 4))
private theorem c_39 : checkTwoVarTree true (-606208) (827392) (16384) (8192) (-1032192) (81920) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨13,-39⟩ 4) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-19⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨8,-31⟩ 4) (.leaf ⟨0,0⟩ ⟨100,8⟩ ⟨11,-40⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨22,-61⟩ 3) (.leaf ⟨0,0⟩ ⟨98,2⟩ ⟨12,-39⟩ 3))))
private theorem c_40 : checkTwoVarTree true (-606208) (843776) (16384) (8192) (-1032192) (81920) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1032192) (81920) (16384) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.leaf ⟨40,-6⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)
private theorem c_42 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-999424) (81920) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (81920) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨17,41⟩ ⟨24,0⟩ 3) (.leaf ⟨0,0⟩ ⟨124,-8⟩ ⟨17,-53⟩ 3)) (.leaf ⟨0,0⟩ ⟨134,6⟩ ⟨29,-58⟩ 7)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,2⟩ ⟨23,-60⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨122,18⟩ ⟨25,-59⟩ 4))))
private theorem c_44 : checkTwoVarTree true (-606208) (827392) (16384) (8192) (-1032192) (114688) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨8,-19⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨124,-8⟩ ⟨18,-61⟩ 3) (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨13,-39⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,4⟩ ⟨23,-61⟩ 5)))
private theorem c_45 : checkTwoVarTree true (-606208) (843776) (16384) (8192) (-1032192) (114688) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1032192) (114688) (16384) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.leaf ⟨60,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 3)
private theorem c_47 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-999424) (114688) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (114688) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (98304) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitX2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-1015808) (98304) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitY2 t_35 t_50
private theorem c_51 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (98304) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_35 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-1032192) (81920) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-50⟩ ⟨20,-47⟩ 3)) (.splitX3 .skip (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨116,4⟩ ⟨10,-61⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨12,-65⟩ 4)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨114,14⟩ ⟨12,-61⟩ 4)) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨7,-32⟩ 4))) (.splitY3 (.leaf ⟨0,-1⟩ ⟨200,-56⟩ ⟨13,-48⟩ 7) (.splitX3 .skip (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3)))))
private theorem c_53 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1032192) (81920) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨64,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) .skip)
private theorem c_54 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-1032192) (81920) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-1032192) (81920) (16384) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1032192) (81920) (16384) (16384) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.leaf ⟨46,-8⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3)
private theorem c_57 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-999424) (81920) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (81920) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨-1,-1⟩ ⟨-1,2⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,6⟩ ⟨19,-58⟩ 3)))) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨88,4⟩ ⟨-1,-2⟩ ⟨-1,2⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨68,4⟩ ⟨9,-31⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,4⟩ ⟨-2,-2⟩ ⟨-1,2⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,-4⟩ ⟨6,-31⟩ 4)))))) .skip)) (.leaf ⟨64,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3))
private theorem c_59 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (114688) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (98304) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_51 t_60
private theorem c_61 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-1015808) (98304) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_51 c_60
private def t_62 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_62 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-950272) (98304) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-983040) (98304) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_22 t_63
private theorem c_64 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-983040) (65536) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_22 c_63
private def t_65 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_65 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-851968) (65536) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (65536) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,12⟩ ⟨27,-58⟩ 8) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨21,-59⟩ 4)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,-10⟩ ⟨13,-32⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨134,-28⟩ ⟨19,-63⟩ 6) (.leaf ⟨0,0⟩ ⟨95,174⟩ ⟨96,0⟩ 4)))) (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3))
private theorem c_67 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (147456) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨117,143⟩ ⟨96,-14⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨95,157⟩ ⟨80,0⟩ 3) (.leaf ⟨0,0⟩ ⟨37,54⟩ ⟨32,-2⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨51,-3⟩ ⟨8,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-10⟩ ⟨17,-38⟩ 6)) (.leaf ⟨0,0⟩ ⟨35,4⟩ ⟨7,-9⟩ 7)))
private theorem c_68 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (180224) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (163840) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,12⟩ ⟨34,-55⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨35,-54⟩ 4))) .skip)) (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨-1,2⟩ 3))
private theorem c_70 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (147456) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,6⟩ ⟨37,-53⟩ 4)) .skip) .skip))
private theorem c_71 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1032192) (180224) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.leaf ⟨112,10⟩ ⟨0,0⟩ ⟨-1,2⟩ 6)) (.splitY3 (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,18⟩ ⟨39,-55⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-606208) (794624) (16384) (8192) (-999424) (180224) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨110,2⟩ ⟨23,-35⟩ 3) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨12,-17⟩ 4)) (.splitY3 (.leaf ⟨120,6⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨132,12⟩ ⟨35,-55⟩ 3) (.leaf ⟨0,0⟩ ⟨54,2⟩ ⟨11,-18⟩ 2))))
private theorem c_73 : checkTwoVarTree true (-606208) (811008) (16384) (8192) (-999424) (180224) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-999424) (180224) (16384) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (180224) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitY3 t_70 t_75
private theorem c_76 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (163840) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitX2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-1015808) (163840) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,2⟩ ⟨25,-36⟩ 3) (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨22,-35⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,6⟩ ⟨23,-38⟩ 3)) (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨14,-23⟩ 5)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨114,2⟩ ⟨25,-39⟩ 5) (.leaf ⟨0,0⟩ ⟨126,8⟩ ⟨25,-37⟩ 3)) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨15,-22⟩ 5)))
private theorem c_78 : checkTwoVarTree true (-638976) (835584) (16384) (16384) (-1015808) (163840) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨31,-58⟩ 4) (.leaf ⟨0,0⟩ ⟨136,10⟩ ⟨33,-57⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨27,-58⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,6⟩ ⟨29,-57⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨18,-37⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨25,-61⟩ 4) (.leaf ⟨0,0⟩ ⟨142,2⟩ ⟨27,-60⟩ 4)))) (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨-1,2⟩ 4))
private theorem c_79 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (147456) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨34,2⟩ ⟨9,-14⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨30,-55⟩ 6) (.leaf ⟨0,0⟩ ⟨93,148⟩ ⟨96,-8⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨21,1⟩ ⟨4,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨140,8⟩ ⟨30,-59⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨23,-37⟩ 3) (.leaf ⟨0,0⟩ ⟨54,1⟩ ⟨10,-18⟩ 6)) (.leaf ⟨0,0⟩ ⟨42,2⟩ ⟨6,-11⟩ 5)))
private theorem c_80 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (180224) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (163840) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-1015808) (163840) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY2 t_77 t_82
private theorem c_83 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (163840) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨72,2⟩ ⟨8,-11⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨17,-22⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨8,-11⟩ 5)) (.leaf ⟨66,1⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,-11⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨196,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨8,-11⟩ 4))))
private theorem c_84 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-950272) (163840) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (163840) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨47,77⟩ ⟨48,-2⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨50,163⟩ ⟨80,16⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨23,-37⟩ 3) (.leaf ⟨0,0⟩ ⟨50,1⟩ ⟨10,-18⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-34⟩ 6)))
private theorem c_86 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (212992) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨59,87⟩ ⟨48,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨47,-8⟩ ⟨8,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨73,87⟩ ⟨48,-8⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨23,-38⟩ 6)))
private theorem c_87 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (245760) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-1015808) (229376) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .skip
private theorem c_89 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1032192) (212992) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨13,-30⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨14,-29⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨40,-53⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨53,89⟩ ⟨48,0⟩ 3))))
private theorem c_90 : checkTwoVarTree true (-606208) (794624) (16384) (8192) (-999424) (212992) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨23,-3⟩ ⟨4,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨108,4⟩ ⟨26,-33⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨134,10⟩ ⟨37,-53⟩ 3) (.leaf ⟨0,0⟩ ⟨11,0⟩ ⟨2,-4⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨44,-3⟩ ⟨8,-16⟩ 2))))
private theorem c_91 : checkTwoVarTree true (-606208) (811008) (16384) (8192) (-999424) (212992) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-999424) (212992) (16384) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (212992) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-57⟩ 5) (.leaf ⟨0,0⟩ ⟨126,-8⟩ ⟨28,-55⟩ 6)) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨22,-3⟩ ⟨4,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨116,2⟩ ⟨28,-39⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨102,4⟩ ⟨25,-33⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨104,159⟩ ⟨80,0⟩ 3))))))
private theorem c_94 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (245760) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-1015808) (229376) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_88 t_95
private theorem c_96 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-1015808) (229376) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_88 c_95
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨11,-1⟩ ⟨2,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨26,-3⟩ ⟨4,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨16,-21⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨24,-5⟩ ⟨4,-8⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨17,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨110,6⟩ ⟨17,-21⟩ 2))))
private theorem c_97 : checkTwoVarTree true (-638976) (835584) (16384) (16384) (-1015808) (229376) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨73,141⟩ ⟨80,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨148,18⟩ ⟨36,-59⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,4⟩ ⟨25,-36⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨108,4⟩ ⟨22,-35⟩ 3) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨23,-35⟩ 3))) (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨23,-38⟩ 6)))
private theorem c_98 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (212992) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨107,166⟩ ⟨96,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨71,163⟩ ⟨80,8⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨25,-4⟩ ⟨4,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨96,16⟩ ⟨24,-33⟩ 5)) (.leaf ⟨0,0⟩ ⟨132,12⟩ ⟨25,-36⟩ 6)))
private theorem c_99 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (245760) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-606208) (835584) (16384) (16384) (-1015808) (229376) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-1015808) (229376) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY2 t_96 t_101
private theorem c_102 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (229376) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_96 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨9,-10⟩ 6) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨19,-20⟩ 7)) (.splitY3 (.leaf ⟨0,0⟩ ⟨86,4⟩ ⟨9,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨9,-10⟩ 3)))
private theorem c_103 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-950272) (229376) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨20,-20⟩ 5)) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨8,-11⟩ 3)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨17,-35⟩ 3) (.leaf ⟨0,0⟩ ⟨12,-1⟩ ⟨2,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨47,0⟩ ⟨8,-10⟩ 4)) (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨4,-5⟩ 3)))
private theorem c_104 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-950272) (229376) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨62,0⟩ ⟨5,-5⟩ 7) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨70,4⟩ ⟨7,-11⟩ 5) (.leaf ⟨0,0⟩ ⟨72,4⟩ ⟨8,-11⟩ 8)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_106 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-950272) (229376) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_102 t_107
private theorem c_108 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (229376) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_102 c_107
private def t_109 : TwoVarTree := .splitY3 t_85 t_108
private theorem c_109 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_85 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨10,-31⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨22,-61⟩ 3))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨14,-61⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨63,0⟩ ⟨8,-30⟩ 4)))))) .skip)) (.leaf ⟨56,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 5))
private theorem c_110 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (147456) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,4⟩ ⟨16,-29⟩ 3))) (.splitY3 (.leaf ⟨124,6⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 2))))) .skip))
private theorem c_111 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-1015808) (180224) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨23,-58⟩ 8) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨25,-58⟩ 4)) .skip))
private theorem c_112 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1032192) (180224) (16384) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 5) (.leaf ⟨0,0⟩ ⟨146,12⟩ ⟨29,-59⟩ 7)) (.splitY3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 6) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨15,-37⟩ 3))))
private theorem c_113 : checkTwoVarTree true (-573440) (827392) (16384) (8192) (-999424) (180224) (16384) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨16,-39⟩ 5) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨48,-2⟩ ⟨6,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨138,4⟩ ⟨24,-37⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨13,-31⟩ 3) (.leaf ⟨1,0⟩ ⟨156,34⟩ ⟨20,-15⟩ 3))))
private theorem c_114 : checkTwoVarTree true (-573440) (843776) (16384) (8192) (-999424) (180224) (16384) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-999424) (180224) (16384) (16384) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX3 t_112 t_115
private theorem c_116 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1015808) (180224) (32768) (16384) t_116 = true := combine_splitX3 (by decide) c_112 c_115
private def t_117 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨58,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨68,1⟩ ⟨11,-30⟩ 5))) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-31⟩ 7) (.leaf ⟨0,0⟩ ⟨106,14⟩ ⟨21,-36⟩ 3)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨68,-10⟩ ⟨8,-31⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,16⟩ ⟨22,-35⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨60,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨-1,-1⟩ ⟨-1,2⟩ 2))))))
private theorem c_117 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-1015808) (180224) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-1015808) (180224) (32768) (16384) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY2 t_111 t_118
private theorem c_119 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (180224) (32768) (16384) t_119 = true := combine_splitY2 (by decide) c_111 c_118
private def t_120 : TwoVarTree := .splitY3 t_110 t_119
private theorem c_120 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (163840) (32768) (32768) t_120 = true := combine_splitY3 (by decide) c_110 c_119
private def t_121 : TwoVarTree := (.leaf ⟨100,-40⟩ ⟨-2,-1⟩ ⟨1,2⟩ 3)
private theorem c_121 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-950272) (163840) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (163840) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,4⟩ ⟨17,-28⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨43,94⟩ ⟨48,2⟩ 3))) .skip)) .skip)) (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨106,175⟩ ⟨96,-4⟩ 3)) .skip) .skip))) .skip))
private theorem c_123 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-1015808) (229376) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨37,81⟩ ⟨48,0⟩ 5) .skip))
private theorem c_124 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1032192) (212992) (16384) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨136,6⟩ ⟨31,-57⟩ 3) (.leaf ⟨0,0⟩ ⟨47,0⟩ ⟨8,-16⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨32,-55⟩ 3) (.leaf ⟨0,0⟩ ⟨46,-1⟩ ⟨8,-16⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,14⟩ ⟨27,-60⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,20⟩ ⟨29,-59⟩ 3))))
private theorem c_125 : checkTwoVarTree true (-573440) (827392) (16384) (8192) (-999424) (212992) (16384) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨18,-37⟩ 6) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,6⟩ ⟨24,-61⟩ 3) (.leaf ⟨1,0⟩ ⟨146,22⟩ ⟨19,-14⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨142,2⟩ ⟨26,-59⟩ 3) (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨18,-22⟩ 3))))
private theorem c_126 : checkTwoVarTree true (-573440) (843776) (16384) (8192) (-999424) (212992) (16384) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-999424) (212992) (16384) (16384) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX3 t_124 t_127
private theorem c_128 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1015808) (212992) (32768) (16384) t_128 = true := combine_splitX3 (by decide) c_124 c_127
private def t_129 : TwoVarTree := .skip
private theorem c_129 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1032192) (245760) (16384) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨22,-35⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨98,12⟩ ⟨23,-34⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨31,-58⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨140,8⟩ ⟨33,-56⟩ 3))))
private theorem c_130 : checkTwoVarTree true (-573440) (827392) (16384) (8192) (-999424) (245760) (16384) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨23,1⟩ ⟨4,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨21,-35⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨136,10⟩ ⟨27,-58⟩ 3) (.leaf ⟨1,0⟩ ⟨144,18⟩ ⟨20,-21⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨158,18⟩ ⟨21,-28⟩ 3))))
private theorem c_131 : checkTwoVarTree true (-573440) (843776) (16384) (8192) (-999424) (245760) (16384) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-999424) (245760) (16384) (16384) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitX3 t_129 t_132
private theorem c_133 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1015808) (245760) (32768) (16384) t_133 = true := combine_splitX3 (by decide) c_129 c_132
private def t_134 : TwoVarTree := .splitY3 t_128 t_133
private theorem c_134 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-1015808) (229376) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_128 c_133
private def t_135 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨130,2⟩ ⟨22,-59⟩ 5)) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨108,12⟩ ⟨23,-35⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨25,-18⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨21,-34⟩ 3))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨15,-37⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨158,-4⟩ ⟨26,-61⟩ 3))) .skip))))
private theorem c_135 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-1015808) (229376) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-1015808) (229376) (32768) (32768) t_136 = true := combine_splitX2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitY2 t_123 t_136
private theorem c_137 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (229376) (32768) (32768) t_137 = true := combine_splitY2 (by decide) c_123 c_136
private def t_138 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 7) (.leaf ⟨52,-42⟩ ⟨-2,0⟩ ⟨1,1⟩ 4)))
private theorem c_138 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,6⟩ ⟨15,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨150,16⟩ ⟨15,-18⟩ 4)) (.leaf ⟨1,0⟩ ⟨198,-16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,18⟩ ⟨22,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨170,26⟩ ⟨22,-21⟩ 4)) (.leaf ⟨0,0⟩ ⟨80,4⟩ ⟨9,-10⟩ 2)))
private theorem c_139 : checkTwoVarTree true (-573440) (827392) (16384) (8192) (-950272) (229376) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨12,-11⟩ 5) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨8,-11⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨17,-20⟩ 4) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨9,-11⟩ 2)))
private theorem c_140 : checkTwoVarTree true (-573440) (843776) (16384) (8192) (-950272) (229376) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_141 = true := combine_splitY2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨60,-8⟩ ⟨-2,0⟩ ⟨1,1⟩ 2) (.leaf ⟨64,-1⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨52,-36⟩ ⟨-2,0⟩ ⟨1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨12,-11⟩ 7)))
private theorem c_142 : checkTwoVarTree true (-540672) (827392) (16384) (8192) (-950272) (229376) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨156,16⟩ ⟨17,-20⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨124,16⟩ ⟨15,-18⟩ 6) (.leaf ⟨1,0⟩ ⟨156,32⟩ ⟨19,-19⟩ 3))) (.leaf ⟨1,0⟩ ⟨214,-12⟩ ⟨10,-11⟩ 3)))
private theorem c_143 : checkTwoVarTree true (-540672) (843776) (16384) (8192) (-950272) (229376) (32768) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitX2 t_141 t_144
private theorem c_145 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-950272) (229376) (32768) (32768) t_145 = true := combine_splitX2 (by decide) c_141 c_144
private def t_146 : TwoVarTree := .splitY2 t_138 t_145
private theorem c_146 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_146 = true := combine_splitY2 (by decide) c_138 c_145
private def t_147 : TwoVarTree := .splitX3 t_137 t_146
private theorem c_147 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (229376) (65536) (32768) t_147 = true := combine_splitX3 (by decide) c_137 c_146
private def t_148 : TwoVarTree := .splitY3 t_122 t_147
private theorem c_148 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_148 = true := combine_splitY3 (by decide) c_122 c_147
private def t_149 : TwoVarTree := .splitX2 t_109 t_148
private theorem c_149 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-983040) (196608) (65536) (65536) t_149 = true := combine_splitX2 (by decide) c_109 c_148
private def t_150 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_150 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitX3 t_149 t_150
private theorem c_151 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (196608) (131072) (65536) t_151 = true := combine_splitX3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY3 t_66 t_151
private theorem c_152 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (131072) (131072) (131072) t_152 = true := combine_splitY3 (by decide) c_66 c_151

def s3_tree_51 : TwoVarTree := t_152
theorem s3_cert_51 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_51 = true := c_152

end DualSmale
