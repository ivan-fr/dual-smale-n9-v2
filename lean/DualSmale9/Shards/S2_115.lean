import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 6)) (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 4) (.leafQ3 6))))
private theorem c_0 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-1015808) (-245760) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 6) (.leaf ⟨13,68⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,20⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,8⟩ 4)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,4⟩ 6) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,0⟩ 5))))
private theorem c_1 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-1032192) (-212992) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leafQ3 5) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,0⟩ 4)) (.leaf ⟨-2,69⟩ ⟨128,18⟩ ⟨0,0⟩ 4)))
private theorem c_2 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-999424) (-221184) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,22⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,34⟩ 4)) (.leafQ3 5)) (.splitX2 (.splitY2 (.leaf ⟨-10,93⟩ ⟨138,14⟩ ⟨0,0⟩ 3) (.leaf ⟨3,69⟩ ⟨126,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,35⟩ ⟨72,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-999424) (-204800) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-999424) (-212992) (16384) (16384) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-1015808) (-212992) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY3 t_0 t_5
private theorem c_6 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨21,126⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-24⟩ ⟨-9,-144⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨98,-14⟩ ⟨-7,-159⟩ ⟨0,0⟩ 3) (.leaf ⟨8,37⟩ ⟨72,-4⟩ ⟨0,0⟩ 2)))
private theorem c_7 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-950272) (-229376) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-983040) (-229376) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-40⟩ 5)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨106,18⟩ 2) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-32⟩ 4)))
private theorem c_9 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1032192) (-188416) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨94,30⟩ 2) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,32⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,34⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,16⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,20⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,20⟩ 4))))
private theorem c_10 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1032192) (-172032) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1032192) (-180224) (16384) (16384) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-20⟩ 4)) (.leaf ⟨114,-38⟩ ⟨-32,-143⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨76,-28⟩ 6) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,12⟩ 5)))
private theorem c_12 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-999424) (-188416) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,38⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,38⟩ 4)) (.leaf ⟨31,98⟩ ⟨128,-22⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,30⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,28⟩ 4)) (.leaf ⟨35,74⟩ ⟨128,-20⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-999424) (-172032) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-999424) (-180224) (16384) (16384) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1015808) (-180224) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,14⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-16⟩ 5))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,6⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,24⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-10⟩ 5))))
private theorem c_16 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1032192) (-155648) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-14⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,16⟩ 6) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-8⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,-10⟩ 6)))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨124,-12⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,12⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-20⟩ 6))))
private theorem c_17 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1032192) (-139264) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1032192) (-147456) (16384) (16384) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,94⟩ ⟨130,18⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-16⟩ ⟨-21,-144⟩ ⟨0,0⟩ 5))
private theorem c_19 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-999424) (-147456) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_15 t_20
private theorem c_21 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨112,-20⟩ ⟨1,-144⟩ ⟨0,0⟩ 3) (.leaf ⟨46,-10⟩ ⟨-1,-72⟩ ⟨0,0⟩ 3))
private theorem c_22 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-950272) (-163840) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-983040) (-163840) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨94,-24⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-36⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-32⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨102,18⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨80,-30⟩ 6) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,24⟩ 6)))) (.splitY2 (.leaf ⟨96,-28⟩ ⟨-39,-151⟩ ⟨0,0⟩ 3) (.leaf ⟨3,70⟩ ⟨136,10⟩ ⟨0,0⟩ 2)))
private theorem c_24 : checkTwoVarTree false (540672) (901120) (16384) (16384) (-1015808) (-180224) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 3) (.leaf ⟨5,79⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-32⟩ 4) (.leaf ⟨7,80⟩ ⟨132,-12⟩ ⟨0,0⟩ 4))) (.leaf ⟨32,-8⟩ ⟨-13,-53⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,68⟩ ⟨132,12⟩ ⟨0,0⟩ 5))
private theorem c_25 : checkTwoVarTree false (540672) (901120) (16384) (16384) (-1015808) (-147456) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (540672) (901120) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨15,66⟩ ⟨128,-10⟩ ⟨0,0⟩ 4) .skip)
private theorem c_27 : checkTwoVarTree false (573440) (901120) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3)
private theorem c_29 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-950272) (-163840) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-983040) (-163840) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-983040) (-163840) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := .splitY3 t_8 t_31
private theorem c_32 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-983040) (-196608) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_8 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨-1,-1⟩ ⟨0,1⟩ ⟨96,18⟩ 6)) (.splitX2 (.splitY3 (.leafQ3 3) (.leaf ⟨23,69⟩ ⟨128,-14⟩ ⟨0,0⟩ 4)) .skip))) (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 4))
private theorem c_33 : checkTwoVarTree false (622592) (868352) (32768) (16384) (-983040) (-229376) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.leafQ3 5) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,2⟩ ⟨122,-12⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,24⟩ 7))) (.leaf ⟨11,66⟩ ⟨126,18⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨7,61⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,69⟩ ⟨128,20⟩ ⟨0,0⟩ 2)) .skip)) .skip) (.leaf ⟨21,49⟩ ⟨120,0⟩ ⟨0,0⟩ 5))
private theorem c_34 : checkTwoVarTree false (622592) (868352) (32768) (16384) (-983040) (-163840) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (622592) (868352) (32768) (16384) (-983040) (-196608) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree false (622592) (901120) (32768) (16384) (-983040) (-196608) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (622592) (884736) (32768) (32768) (-983040) (-196608) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_32 t_37
private theorem c_38 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-983040) (-196608) (65536) (65536) t_38 = true := combine_splitX2 (by decide) c_32 c_37
private def t_39 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 2))
private theorem c_39 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-851968) (-196608) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-917504) (-196608) (131072) (65536) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-10⟩ 6) (.splitX2 (.leaf ⟨104,-14⟩ ⟨-7,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,14⟩ 8)))) (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨112,-24⟩ ⟨-9,-143⟩ ⟨0,0⟩ 6) (.leaf ⟨14,43⟩ ⟨64,-4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨104,-26⟩ ⟨-32,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨24,87⟩ ⟨128,-4⟩ ⟨0,0⟩ 4))))) (.leaf ⟨112,-16⟩ ⟨-3,-144⟩ ⟨0,0⟩ 4))
private theorem c_41 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨42,-32⟩ 4) (.leaf ⟨20,87⟩ ⟨126,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨58,99⟩ ⟨144,-46⟩ ⟨0,0⟩ 6) (.leaf ⟨10,44⟩ ⟨64,-3⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨9,29⟩ ⟨40,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨10,44⟩ ⟨64,-5⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨24,47⟩ ⟨68,-19⟩ ⟨0,0⟩ 4) (.leaf ⟨4,89⟩ ⟨128,14⟩ ⟨0,0⟩ 3)))))
private theorem c_42 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1032192) (-81920) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.leaf ⟨48,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 3)
private theorem c_43 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-999424) (-81920) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_41 t_44
private theorem c_45 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,-8⟩ 5) (.leaf ⟨12,91⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,0⟩ 8)) (.leaf ⟨0,42⟩ ⟨62,1⟩ ⟨0,0⟩ 6))) (.leaf ⟨96,-16⟩ ⟨-16,-143⟩ ⟨0,0⟩ 3))
private theorem c_46 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 3)) (.leaf ⟨-3,75⟩ ⟨116,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,14⟩ 4)) (.leaf ⟨9,75⟩ ⟨114,-22⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,93⟩ ⟨144,16⟩ ⟨0,0⟩ 5))
private theorem c_47 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1032192) (-90112) (16384) (8192) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨7,87⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨3,75⟩ ⟨116,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,87⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨11,46⟩ ⟨80,-4⟩ ⟨0,0⟩ 4))) (.leaf ⟨14,47⟩ ⟨78,-12⟩ ⟨0,0⟩ 4))
private theorem c_48 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1032192) (-73728) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1032192) (-81920) (16384) (16384) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.leaf ⟨88,-24⟩ ⟨-23,-143⟩ ⟨0,0⟩ 2)
private theorem c_50 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-999424) (-81920) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_46 t_51
private theorem c_52 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitY2 t_45 t_52
private theorem c_53 : checkTwoVarTree false (540672) (868352) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,20⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 5) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,10⟩ 6) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,-6⟩ 5)))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨110,0⟩ 4)) (.splitX2 (.leaf ⟨17,91⟩ ⟨144,12⟩ ⟨0,0⟩ 3) (.leaf ⟨11,39⟩ ⟨68,-4⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree false (573440) (860160) (16384) (8192) (-1032192) (-114688) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.leaf ⟨20,79⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)
private theorem c_55 : checkTwoVarTree false (573440) (860160) (16384) (8192) (-999424) (-114688) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (573440) (860160) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,90⟩ ⟨132,0⟩ ⟨0,0⟩ 6) (.leaf ⟨11,38⟩ ⟨68,-6⟩ ⟨0,0⟩ 4)) (.leaf ⟨10,40⟩ ⟨68,-3⟩ ⟨0,0⟩ 3))
private theorem c_57 : checkTwoVarTree false (573440) (860160) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (573440) (860160) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨35,69⟩ ⟨134,-22⟩ ⟨0,0⟩ 4) (.leaf ⟨19,64⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨18,67⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨15,62⟩ ⟨112,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨27,64⟩ ⟨140,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,34⟩ ⟨68,-4⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree false (573440) (876544) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (573440) (868352) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_53 t_60
private theorem c_61 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_53 c_60
private def t_62 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3)
private theorem c_62 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-950272) (-98304) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-983040) (-98304) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,-22⟩ ⟨-32,-151⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨112,-18⟩ ⟨-15,-159⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨21,87⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨5,88⟩ ⟨128,14⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,86⟩ ⟨128,2⟩ ⟨0,0⟩ 4))) (.leaf ⟨96,-8⟩ ⟨3,-136⟩ ⟨0,0⟩ 3))
private theorem c_64 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,4⟩ ⟨2,-147⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,-16⟩ ⟨-22,-151⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨11,88⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨96,-14⟩ ⟨-13,-143⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,-16⟩ ⟨-5,-144⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨96,-18⟩ ⟨-19,-144⟩ ⟨0,0⟩ 2))) (.leaf ⟨3,87⟩ ⟨128,-20⟩ ⟨0,0⟩ 5))) (.leaf ⟨96,-16⟩ ⟨-11,-144⟩ ⟨0,0⟩ 3))
private theorem c_65 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree false (540672) (860160) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨17,86⟩ ⟨128,-20⟩ ⟨0,0⟩ 5) (.leaf ⟨9,53⟩ ⟨88,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,30⟩ ⟨48,-10⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,82⟩ ⟨136,-4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨8,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,49⟩ ⟨218,44⟩ ⟨0,1⟩ 3)) (.leaf ⟨96,-24⟩ ⟨-27,-176⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree false (540672) (876544) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree false (540672) (868352) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨20,53⟩ ⟨218,20⟩ ⟨0,1⟩ 4) (.leaf ⟨20,65⟩ ⟨120,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨17,56⟩ ⟨218,18⟩ ⟨0,1⟩ 3) (.leaf ⟨22,61⟩ ⟨120,-20⟩ ⟨0,0⟩ 4)) (.leaf ⟨24,-2⟩ ⟨5,-44⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree false (573440) (860160) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨25,62⟩ ⟨128,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨4,65⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,69⟩ ⟨144,20⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨17,64⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨11,58⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)))
private theorem c_70 : checkTwoVarTree false (573440) (876544) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (573440) (868352) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitX2 (.leaf ⟨47,-4⟩ ⟨8,-80⟩ ⟨0,0⟩ 2) (.leaf ⟨80,-24⟩ ⟨-7,-174⟩ ⟨0,0⟩ 2))
private theorem c_73 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-950272) (-32768) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-983040) (-32768) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY3 t_63 t_74
private theorem c_75 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-983040) (-65536) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_63 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,37⟩ ⟨62,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,64⟩ ⟨112,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-24⟩ ⟨-32,-175⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,43⟩ ⟨76,0⟩ ⟨0,0⟩ 4) (.leaf ⟨14,65⟩ ⟨128,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,-16⟩ ⟨-15,-159⟩ ⟨0,0⟩ 2))) (.leaf ⟨3,69⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-7,67⟩ ⟨136,38⟩ ⟨0,0⟩ 4) .skip))
private theorem c_76 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2)
private theorem c_77 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-950272) (-98304) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-983040) (-98304) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,63⟩ ⟨112,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨2,10⟩ ⟨216,40⟩ ⟨1,1⟩ 4)) (.leaf ⟨11,55⟩ ⟨118,-8⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,32⟩ ⟨62,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,6⟩ ⟨218,56⟩ ⟨1,1⟩ 4)) (.leaf ⟨6,8⟩ ⟨168,-40⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨5,23⟩ ⟨54,-7⟩ ⟨0,0⟩ 5) (.leaf ⟨1,21⟩ ⟨52,4⟩ ⟨0,0⟩ 6)))
private theorem c_79 : checkTwoVarTree false (540672) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.leaf ⟨6,23⟩ ⟨56,-1⟩ ⟨0,0⟩ 5) .skip)
private theorem c_80 : checkTwoVarTree false (573440) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.leaf ⟨5,13⟩ ⟨42,-2⟩ ⟨0,0⟩ 4)
private theorem c_82 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-950272) (-32768) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-983040) (-32768) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_78 t_83
private theorem c_84 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-983040) (-65536) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_78 c_83
private def t_85 : TwoVarTree := .splitY2 t_75 t_84
private theorem c_85 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-983040) (-65536) (65536) (65536) t_85 = true := combine_splitY2 (by decide) c_75 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨19,66⟩ ⟨128,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨12,67⟩ ⟨128,2⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨7,66⟩ ⟨130,8⟩ ⟨0,0⟩ 5) (.leaf ⟨80,0⟩ ⟨51,-160⟩ ⟨0,0⟩ 2))) .skip) .skip) (.leaf ⟨3,25⟩ ⟨63,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,67⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) .skip) (.leaf ⟨11,26⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_86 : checkTwoVarTree false (622592) (884736) (32768) (32768) (-983040) (-65536) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-983040) (-65536) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_88 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-851968) (-65536) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-917504) (-65536) (131072) (65536) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY3 t_40 t_89
private theorem c_90 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-917504) (-131072) (131072) (131072) t_90 = true := combine_splitY3 (by decide) c_40 c_89

def s2_tree_115 : TwoVarTree := t_90
theorem s2_cert_115 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-917504) (-131072) (131072) (131072) s2_tree_115 = true := c_90

end DualSmale
