import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_0 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-1015808) (-245760) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 4) (.leafQ3 5)))) (.splitX3 (.leafQ3 6) (.splitY3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_1 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-1015808) (-212992) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leafQ3 5))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_3 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-950272) (-245760) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨120,12⟩ ⟨33,-104⟩ ⟨0,0⟩ 5) (.leaf ⟨21,118⟩ ⟨128,6⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨26,-75⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-12⟩ ⟨29,-122⟩ ⟨0,0⟩ 6)))
private theorem c_4 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-950272) (-212992) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 4) (.leaf ⟨128,8⟩ ⟨61,-117⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 3))
private theorem c_5 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-950272) (-212992) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-950272) (-212992) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_3 t_6
private theorem c_7 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-950272) (-229376) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-983040) (-229376) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨0,1⟩ ⟨96,8⟩ 7))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,24⟩ 5)))))
private theorem c_9 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-1032192) (-180224) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.leafQ3 5) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-24⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,28⟩ 4)) (.leafQ3 5)))
private theorem c_10 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-999424) (-188416) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,26⟩ 7) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,20⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,28⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,34⟩ 6) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,26⟩ 6))))
private theorem c_11 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-999424) (-172032) (16384) (8192) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-999424) (-180224) (16384) (16384) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leafQ3 4))))
private theorem c_14 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-1032192) (-180224) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leafQ3 5) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,20⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,16⟩ 5)) (.leaf ⟨40,69⟩ ⟨132,-18⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-999424) (-180224) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-1015808) (-180224) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,28⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨122,-2⟩ 4))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-32⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-8⟩ 4))))))
private theorem c_18 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-1032192) (-147456) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,30⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,6⟩ 5)) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,28⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,20⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,36⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,26⟩ 4)) (.leaf ⟨10,57⟩ ⟨68,-1⟩ ⟨0,0⟩ 4))))
private theorem c_19 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-999424) (-155648) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,18⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,-8⟩ 4)) (.leaf ⟨124,-18⟩ ⟨6,-107⟩ ⟨0,0⟩ 7))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,12⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-12⟩ 5)) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,-8⟩ 6) (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 7))) (.leaf ⟨1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 7)))
private theorem c_20 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-999424) (-139264) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-999424) (-147456) (16384) (16384) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX3 t_18 t_21
private theorem c_22 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,1⟩ ⟨94,16⟩ 3) (.leafQ3 5)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,2⟩ ⟨128,4⟩ 3) (.leafQ3 4))))
private theorem c_23 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-1032192) (-155648) (16384) (8192) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,16⟩ 7)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨126,-14⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-16⟩ 6)))
private theorem c_24 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1032192) (-139264) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-16⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,16⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,-10⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-16⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,12⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-14⟩ 4))))
private theorem c_25 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-1032192) (-139264) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-1032192) (-139264) (16384) (8192) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_23 t_26
private theorem c_27 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-1032192) (-147456) (16384) (16384) t_27 = true := combine_splitY3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,30⟩ 6) (.leaf ⟨16,61⟩ ⟨64,-4⟩ ⟨0,0⟩ 3)) (.leafQ3 5)) (.splitX2 (.leaf ⟨9,47⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨11,33⟩ ⟨56,-10⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-999424) (-155648) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 6) (.leaf ⟨23,122⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leafQ3 4) (.leaf ⟨25,93⟩ ⟨128,12⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-17,95⟩ ⟨128,46⟩ ⟨0,0⟩ 5) (.leaf ⟨96,2⟩ ⟨47,-159⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-999424) (-139264) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-999424) (-147456) (16384) (16384) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_27 t_30
private theorem c_31 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitX2 t_22 t_31
private theorem c_32 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-1015808) (-147456) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_22 c_31
private def t_33 : TwoVarTree := .splitY3 t_17 t_32
private theorem c_33 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_17 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨24,-71⟩ ⟨0,0⟩ 5) (.leaf ⟨136,-28⟩ ⟨8,-111⟩ ⟨0,0⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨122,18⟩ ⟨34,-105⟩ ⟨0,0⟩ 3) (.leaf ⟨64,8⟩ ⟨23,-61⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,-14⟩ ⟨13,-128⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨128,-18⟩ ⟨16,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨48,-16⟩ ⟨0,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3)))
private theorem c_34 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-950272) (-163840) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-983040) (-163840) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_8 t_35
private theorem c_36 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-983040) (-196608) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_8 c_35
private def t_37 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_37 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-851968) (-196608) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-917504) (-196608) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨24,-69⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,-22⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,0⟩ 5)) (.leaf ⟨120,-20⟩ ⟨4,-107⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨24,-69⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨5,-102⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨68,-14⟩ ⟨-7,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨128,12⟩ ⟨25,-128⟩ ⟨0,0⟩ 2))))))
private theorem c_39 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-1015808) (-114688) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,71⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-51⟩ ⟨0,0⟩ 4) (.leaf ⟨126,-12⟩ ⟨3,-128⟩ ⟨0,0⟩ 8))))
private theorem c_40 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-1015808) (-81920) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨25,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨49,134⟩ ⟨128,-6⟩ ⟨0,0⟩ 4))
private theorem c_42 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-950272) (-98304) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-983040) (-98304) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,136⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-51⟩ ⟨0,0⟩ 3) (.leaf ⟨60,-4⟩ ⟨3,-64⟩ ⟨0,0⟩ 5)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,129⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨112,-8⟩ ⟨1,-103⟩ ⟨0,0⟩ 3) (.leaf ⟨128,2⟩ ⟨19,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨25,111⟩ ⟨128,-8⟩ ⟨0,0⟩ 5)))))
private theorem c_44 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.leaf ⟨112,-4⟩ ⟨25,-89⟩ ⟨0,0⟩ 5) (.leaf ⟨45,118⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))
private theorem c_45 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-950272) (-32768) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-983040) (-32768) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree false (557056) (802816) (32768) (16384) (-983040) (-65536) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨68,-12⟩ ⟨-5,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨63,-7⟩ ⟨-2,-64⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨13,132⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨152,-14⟩ ⟨-3,-160⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.splitX2 .skip (.leaf ⟨112,-16⟩ ⟨-17,-136⟩ ⟨0,0⟩ 4))))) (.leaf ⟨56,-5⟩ ⟨-2,-64⟩ ⟨0,0⟩ 5))))
private theorem c_48 : checkTwoVarTree false (540672) (835584) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨106,-6⟩ 4))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,10⟩ 6) (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,0⟩ 6))))) (.leaf ⟨9,56⟩ ⟨64,-4⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨4,125⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨2,63⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitX3 .skip (.leaf ⟨4,127⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨114,8⟩ ⟨19,-136⟩ ⟨0,0⟩ 4)))
private theorem c_49 : checkTwoVarTree false (573440) (827392) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,14⟩ 5))) (.splitX3 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 5)))) (.leaf ⟨4,47⟩ ⟨64,6⟩ ⟨0,0⟩ 4))
private theorem c_50 : checkTwoVarTree false (573440) (843776) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,4⟩ 5) (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,8⟩ 3)))) (.splitY3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,22⟩ 3))) (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,4⟩ 3)))) (.splitY3 (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4))))
private theorem c_51 : checkTwoVarTree false (573440) (843776) (16384) (8192) (-1032192) (-81920) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.leaf ⟨56,-8⟩ ⟨1,-80⟩ ⟨0,0⟩ 3)
private theorem c_52 : checkTwoVarTree false (573440) (843776) (16384) (8192) (-999424) (-81920) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (573440) (843776) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree false (573440) (843776) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree false (573440) (835584) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitX2 t_48 t_55
private theorem c_56 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.splitX2 (.leaf ⟨128,28⟩ ⟨63,-122⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-16⟩ ⟨15,-144⟩ ⟨0,0⟩ 3))
private theorem c_57 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-950272) (-98304) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-983040) (-98304) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,57⟩ ⟨72,-8⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,49⟩ ⟨64,-8⟩ ⟨0,0⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨24,107⟩ ⟨144,-10⟩ ⟨0,0⟩ 5))))) (.splitY2 (.splitX2 (.leaf ⟨128,-16⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨1,123⟩ ⟨136,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨37,117⟩ ⟨144,-32⟩ ⟨0,0⟩ 4)))
private theorem c_59 : checkTwoVarTree false (540672) (835584) (16384) (16384) (-1015808) (-49152) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨3,44⟩ ⟨60,-4⟩ ⟨0,0⟩ 3))))) (.leaf ⟨114,-4⟩ ⟨5,-144⟩ ⟨0,0⟩ 4))
private theorem c_60 : checkTwoVarTree false (573440) (827392) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,87⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨19,90⟩ ⟨128,-10⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨-1,44⟩ ⟨64,16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨24,-4⟩ ⟨-1,-36⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨3,92⟩ ⟨134,0⟩ ⟨0,0⟩ 6) (.leaf ⟨5,75⟩ ⟨120,4⟩ ⟨0,0⟩ 4))) (.leaf ⟨26,77⟩ ⟨124,-12⟩ ⟨0,0⟩ 3))
private theorem c_61 : checkTwoVarTree false (573440) (843776) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (573440) (835584) (16384) (16384) (-1015808) (-49152) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-1015808) (-49152) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨24,91⟩ ⟨128,-8⟩ ⟨0,0⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,11⟩ ⟨16,-1⟩ ⟨0,0⟩ 7)))))
private theorem c_64 : checkTwoVarTree false (540672) (835584) (16384) (16384) (-1032192) (-16384) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨28,1⟩ ⟨4,-36⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨21,88⟩ ⟨128,-12⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨56,-13⟩ ⟨-7,-80⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,89⟩ ⟨128,2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨3,90⟩ ⟨128,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨48,-4⟩ ⟨1,-72⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,45⟩ ⟨68,6⟩ ⟨0,0⟩ 2)))) (.leaf ⟨2,89⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_65 : checkTwoVarTree false (573440) (835584) (16384) (16384) (-1032192) (-16384) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-1032192) (-16384) (16384) (16384) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-16⟩ ⟨-5,-144⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 3))
private theorem c_67 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-999424) (-16384) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_63 t_68
private theorem c_69 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.splitX2 (.leaf ⟨112,22⟩ ⟨55,-122⟩ ⟨0,0⟩ 3) (.leaf ⟨49,-7⟩ ⟨12,-72⟩ ⟨0,0⟩ 3))
private theorem c_70 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-950272) (-32768) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-983040) (-32768) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_58 t_71
private theorem c_72 : checkTwoVarTree false (557056) (835584) (32768) (16384) (-983040) (-65536) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_58 c_71
private def t_73 : TwoVarTree := .splitY2 t_47 t_72
private theorem c_73 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-983040) (-65536) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_47 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-10⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨106,-4⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,-8⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,-6⟩ 4))))
private theorem c_74 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1032192) (-122880) (16384) (8192) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨102,-4⟩ 5))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,0⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨102,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨100,-4⟩ 5))))
private theorem c_75 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1032192) (-106496) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1032192) (-114688) (16384) (16384) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨112,6⟩ ⟨30,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,0⟩ ⟨19,-63⟩ ⟨0,0⟩ 8))
private theorem c_77 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-999424) (-114688) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1015808) (-114688) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨128,36⟩ ⟨67,-127⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨11,-127⟩ ⟨0,0⟩ 3))) (.leaf ⟨112,26⟩ ⟨63,-127⟩ ⟨0,0⟩ 3)))
private theorem c_79 : checkTwoVarTree false (606208) (802816) (16384) (16384) (-1015808) (-81920) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨106,10⟩ 6) (.leaf ⟨23,101⟩ ⟨136,-4⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,16⟩ 5) (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,12⟩ 6))) (.leaf ⟨20,45⟩ ⟨64,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨112,8⟩ ⟨55,-142⟩ ⟨0,0⟩ 3))
private theorem c_80 : checkTwoVarTree false (638976) (794624) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨106,-2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,14⟩ 4)) (.leaf ⟨-3,45⟩ ⟨64,24⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,12⟩ 6) (.leaf ⟨38,87⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨25,75⟩ ⟨120,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨96,-2⟩ ⟨43,-142⟩ ⟨0,0⟩ 2))
private theorem c_81 : checkTwoVarTree false (638976) (811008) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (638976) (802816) (16384) (16384) (-1015808) (-81920) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1015808) (-81920) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY3 t_78 t_83
private theorem c_84 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 5)
private theorem c_85 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-950272) (-98304) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-983040) (-98304) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨112,-16⟩ ⟨6,-127⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨25,64⟩ ⟨182,16⟩ ⟨0,1⟩ 3))) (.leaf ⟨112,12⟩ ⟨43,-127⟩ ⟨0,0⟩ 4)))
private theorem c_87 : checkTwoVarTree false (606208) (794624) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨31,99⟩ ⟨128,-22⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨112,-8⟩ ⟨17,-144⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨29,63⟩ ⟨192,8⟩ ⟨0,1⟩ 3) (.leaf ⟨112,-16⟩ ⟨17,-158⟩ ⟨0,0⟩ 4))) (.leaf ⟨112,-4⟩ ⟨22,-143⟩ ⟨0,0⟩ 3))
private theorem c_88 : checkTwoVarTree false (606208) (811008) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨19,62⟩ ⟨194,24⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨23,-144⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨29,80⟩ ⟨112,-24⟩ ⟨0,0⟩ 7) (.leaf ⟨26,83⟩ ⟨128,-2⟩ ⟨0,0⟩ 4))) (.leaf ⟨104,-12⟩ ⟨15,-143⟩ ⟨0,0⟩ 3))
private theorem c_89 : checkTwoVarTree false (606208) (811008) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (606208) (811008) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_87 t_90
private theorem c_91 : checkTwoVarTree false (606208) (802816) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨26,47⟩ ⟨64,-22⟩ ⟨0,0⟩ 8) (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 6)) (.leaf ⟨18,43⟩ ⟨64,-10⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,88⟩ ⟨128,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨48,6⟩ ⟨28,-63⟩ ⟨0,0⟩ 3))
private theorem c_92 : checkTwoVarTree false (638976) (794624) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,0⟩ ⟨17,-63⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨23,89⟩ ⟨128,2⟩ ⟨0,0⟩ 3))) (.leaf ⟨104,10⟩ ⟨51,-142⟩ ⟨0,0⟩ 5)) (.leaf ⟨-3,95⟩ ⟨142,30⟩ ⟨0,0⟩ 5)) (.leaf ⟨96,-8⟩ ⟨41,-142⟩ ⟨0,0⟩ 3))
private theorem c_93 : checkTwoVarTree false (638976) (794624) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (638976) (794624) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨56,8⟩ ⟨35,-78⟩ ⟨0,0⟩ 5) (.leaf ⟨96,0⟩ ⟨55,-153⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,-8⟩ ⟨13,-79⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨-3,43⟩ ⟨64,22⟩ ⟨0,0⟩ 5) (.leaf ⟨27,59⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-2⟩ ⟨47,-158⟩ ⟨0,0⟩ 2)))
private theorem c_95 : checkTwoVarTree false (638976) (811008) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (638976) (802816) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_91 t_96
private theorem c_97 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_91 c_96
private def t_98 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 3)
private theorem c_98 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-950272) (-32768) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-983040) (-32768) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_86 t_99
private theorem c_100 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-983040) (-65536) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_86 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,-8⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,8⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,-2⟩ 5) (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨21,93⟩ ⟨128,-10⟩ ⟨0,0⟩ 3))
private theorem c_101 : checkTwoVarTree false (606208) (827392) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,4⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,8⟩ 6)) (.leaf ⟨20,89⟩ ⟨128,-2⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨7,87⟩ ⟨128,10⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨3,88⟩ ⟨130,16⟩ ⟨0,0⟩ 3))) (.leaf ⟨2,45⟩ ⟨64,6⟩ ⟨0,0⟩ 4))) (.leaf ⟨88,-14⟩ ⟨5,-128⟩ ⟨0,0⟩ 3))
private theorem c_102 : checkTwoVarTree false (606208) (827392) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (606208) (827392) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨15,92⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨24,1⟩ ⟨7,-38⟩ ⟨0,0⟩ 3)) (.leaf ⟨15,93⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_104 : checkTwoVarTree false (606208) (843776) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree false (606208) (835584) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.leaf ⟨144,-32⟩ ⟨30,-209⟩ ⟨0,1⟩ 3)
private theorem c_106 : checkTwoVarTree false (638976) (835584) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 2)
private theorem c_108 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-950272) (-98304) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-983040) (-98304) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨104,-16⟩ ⟨3,-142⟩ ⟨0,0⟩ 5) (.leaf ⟨9,43⟩ ⟨64,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,88⟩ ⟨136,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,4⟩ ⟨28,-143⟩ ⟨0,0⟩ 3))
private theorem c_110 : checkTwoVarTree false (606208) (827392) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨84,-8⟩ ⟨9,-120⟩ ⟨0,0⟩ 2)) (.leaf ⟨34,83⟩ ⟨128,-16⟩ ⟨0,0⟩ 6)) (.leaf ⟨-10,87⟩ ⟨128,36⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,73⟩ ⟨120,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,-20⟩ ⟨0,-159⟩ ⟨0,0⟩ 2))
private theorem c_111 : checkTwoVarTree false (606208) (827392) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree false (606208) (827392) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-13,76⟩ ⟨120,40⟩ ⟨0,0⟩ 4) (.leaf ⟨36,63⟩ ⟨126,-34⟩ ⟨0,0⟩ 3)) (.leaf ⟨56,14⟩ ⟨47,-96⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,77⟩ ⟨130,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨25,63⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,73⟩ ⟨148,14⟩ ⟨0,0⟩ 2)))
private theorem c_113 : checkTwoVarTree false (606208) (843776) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (606208) (835584) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨22,61⟩ ⟨116,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨12,67⟩ ⟨128,16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨20,61⟩ ⟨112,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨26,71⟩ ⟨152,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,17⟩ ⟨34,6⟩ ⟨0,0⟩ 2))) (.leaf ⟨10,33⟩ ⟨72,-6⟩ ⟨0,0⟩ 4))
private theorem c_115 : checkTwoVarTree false (638976) (835584) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.leaf ⟨29,60⟩ ⟨140,-12⟩ ⟨0,0⟩ 7)
private theorem c_117 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-950272) (-32768) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX3 t_116 t_117
private theorem c_118 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-983040) (-32768) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY3 t_109 t_118
private theorem c_119 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-983040) (-65536) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_109 c_118
private def t_120 : TwoVarTree := .splitY2 t_100 t_119
private theorem c_120 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-983040) (-65536) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_100 c_119
private def t_121 : TwoVarTree := .splitX2 t_73 t_120
private theorem c_121 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-983040) (-65536) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_73 c_120
private def t_122 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_122 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-851968) (-65536) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX3 t_121 t_122
private theorem c_123 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-917504) (-65536) (131072) (65536) t_123 = true := combine_splitX3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitY3 t_38 t_123
private theorem c_124 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-917504) (-131072) (131072) (131072) t_124 = true := combine_splitY3 (by decide) c_38 c_123

def s2_tree_114 : TwoVarTree := t_124
theorem s2_cert_114 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-917504) (-131072) (131072) (131072) s2_tree_114 = true := c_124

end DualSmale
