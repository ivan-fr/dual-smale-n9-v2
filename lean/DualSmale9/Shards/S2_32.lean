import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,-21⟩ ⟨0,0⟩ ⟨52,-4⟩ 6) (.leaf ⟨1,-21⟩ ⟨0,0⟩ ⟨48,0⟩ 5)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-32⟩ ⟨0,0⟩ ⟨62,0⟩ 4) (.leaf ⟨2,-6⟩ ⟨1,-1⟩ ⟨218,-56⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,-63⟩ ⟨0,0⟩ ⟨112,20⟩ 4) (.leaf ⟨2,-10⟩ ⟨1,-1⟩ ⟨216,-40⟩ 4)) .skip))) (.splitY3 .skip (.leaf ⟨7,-19⟩ ⟨0,0⟩ ⟨48,4⟩ 5))) .skip)
private theorem c_0 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (557056) (-901120) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,-69⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-43⟩ ⟨0,0⟩ ⟨76,0⟩ 4) (.leaf ⟨14,-65⟩ ⟨0,0⟩ ⟨128,6⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,-37⟩ ⟨0,0⟩ ⟨62,0⟩ 4) (.leaf ⟨7,-64⟩ ⟨0,0⟩ ⟨112,14⟩ 3)) .skip))) (.splitY3 .skip (.leaf ⟨-7,-67⟩ ⟨0,0⟩ ⟨136,-38⟩ 4))) .skip)
private theorem c_1 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (557056) (-901120) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (557056) (-901120) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨21,-45⟩ ⟨0,-1⟩ ⟨218,-20⟩ 3) (.leaf ⟨26,-69⟩ ⟨0,0⟩ ⟨132,22⟩ 4)) (.splitX3 (.leaf ⟨-11,-77⟩ ⟨0,0⟩ ⟨124,-12⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨0,-19⟩ ⟨0,0⟩ ⟨30,-2⟩ 3) (.leaf ⟨26,-61⟩ ⟨0,0⟩ ⟨112,24⟩ 4)) (.splitX3 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨-25,143⟩ 3) .skip)))
private theorem c_3 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (540672) (-876544) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-2,-45⟩ ⟨0,0⟩ ⟨64,-8⟩ 3) (.leaf ⟨40,8⟩ ⟨0,0⟩ ⟨-3,64⟩ 3)) (.splitX3 (.leaf ⟨112,40⟩ ⟨0,0⟩ ⟨-50,159⟩ 3) (.leaf ⟨24,5⟩ ⟨0,0⟩ ⟨-7,36⟩ 3)))
private theorem c_4 : checkTwoVarTree false (-1015808) (16384) (32768) (16384) (540672) (-860160) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨6,-45⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨-4,-45⟩ ⟨0,0⟩ ⟨66,-10⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,30⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨16,-89⟩ ⟨0,0⟩ ⟨120,12⟩ 2) (.leaf ⟨-6,-45⟩ ⟨0,0⟩ ⟨64,-12⟩ 3)))) (.splitX3 (.leaf ⟨104,16⟩ ⟨0,0⟩ ⟨-4,143⟩ 3) (.leaf ⟨-6,-45⟩ ⟨0,0⟩ ⟨64,-12⟩ 3)))
private theorem c_5 : checkTwoVarTree false (-1015808) (49152) (32768) (16384) (540672) (-860160) (16384) (8192) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (540672) (-860160) (16384) (8192) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_3 t_6
private theorem c_7 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (540672) (-868352) (16384) (16384) t_7 = true := combine_splitY3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨17,-64⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.splitX2 (.splitX3 (.leaf ⟨25,-62⟩ ⟨0,0⟩ ⟨128,12⟩ 4) (.leaf ⟨4,-65⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨17,-56⟩ ⟨0,-1⟩ ⟨218,-22⟩ 2) (.leaf ⟨22,-61⟩ ⟨0,0⟩ ⟨120,20⟩ 4)) .skip) (.splitX2 (.leaf ⟨20,-53⟩ ⟨0,-1⟩ ⟨218,-20⟩ 4) (.splitX3 (.leaf ⟨18,-75⟩ ⟨0,0⟩ ⟨128,-4⟩ 4) .skip))))
private theorem c_8 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (573440) (-868352) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (557056) (-868352) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (557056) (-868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (557056) (-868352) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨11,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,24⟩ ⟨0,0⟩ 4) (.leaf ⟨13,-46⟩ ⟨0,0⟩ ⟨78,10⟩ 3))) (.splitX3 (.leaf ⟨-3,-23⟩ ⟨0,0⟩ ⟨34,-2⟩ 3) (.leaf ⟨15,-46⟩ ⟨0,0⟩ ⟨80,10⟩ 3)))
private theorem c_12 : checkTwoVarTree false (-1032192) (73728) (16384) (8192) (540672) (-876544) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-26⟩ ⟨0,0⟩ 3) (.leaf ⟨15,-76⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨-12,-91⟩ ⟨0,0⟩ ⟨132,-12⟩ 3) (.leaf ⟨4,-38⟩ ⟨0,0⟩ ⟨60,3⟩ 3)))
private theorem c_13 : checkTwoVarTree false (-1032192) (90112) (16384) (8192) (540672) (-876544) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-1032192) (81920) (16384) (16384) (540672) (-876544) (16384) (8192) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.leaf ⟨-5,-87⟩ ⟨0,0⟩ ⟨126,-2⟩ 3) .skip)
private theorem c_15 : checkTwoVarTree false (-999424) (81920) (16384) (16384) (540672) (-876544) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (540672) (-876544) (16384) (8192) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,22⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-16,-91⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨1,-23⟩ ⟨0,0⟩ ⟨36,-3⟩ 3)))
private theorem c_17 : checkTwoVarTree false (-1032192) (106496) (16384) (8192) (540672) (-876544) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,8⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨108,4⟩ ⟨0,0⟩ 5) (.leaf ⟨16,-91⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨110,8⟩ ⟨0,0⟩ 4) (.leaf ⟨8,-91⟩ ⟨0,0⟩ ⟨136,4⟩ 3))))
private theorem c_18 : checkTwoVarTree false (-1032192) (122880) (16384) (8192) (540672) (-876544) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (540672) (-876544) (16384) (8192) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.leaf ⟨112,28⟩ ⟨0,0⟩ ⟨-30,159⟩ 3) (.leaf ⟨96,-6⟩ ⟨0,0⟩ ⟨4,141⟩ 3))
private theorem c_20 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (540672) (-876544) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (540672) (-876544) (16384) (8192) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_16 t_21
private theorem c_22 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (540672) (-876544) (16384) (8192) t_22 = true := combine_splitY2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,-14⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-13,127⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-13,127⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨18,-87⟩ ⟨0,0⟩ ⟨112,24⟩ 6))) (.splitX3 (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨-11,143⟩ 3) (.leaf ⟨20,-89⟩ ⟨0,0⟩ ⟨128,10⟩ 3)))
private theorem c_23 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (540672) (-860160) (16384) (8192) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-14,127⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-12,127⟩ 4))
private theorem c_24 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (540672) (-860160) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (540672) (-860160) (16384) (8192) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (540672) (-868352) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,-62⟩ ⟨0,0⟩ ⟨112,12⟩ 3) (.leaf ⟨27,-64⟩ ⟨0,0⟩ ⟨140,12⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨35,-69⟩ ⟨0,0⟩ ⟨134,22⟩ 4) (.leaf ⟨19,-64⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip))
private theorem c_27 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (573440) (-876544) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨3,-74⟩ ⟨0,0⟩ ⟨112,-4⟩ 3) (.leaf ⟨11,-38⟩ ⟨0,0⟩ ⟨68,6⟩ 4)) (.splitX3 (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨-1,72⟩ 3) .skip))
private theorem c_28 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (573440) (-860160) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨110,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨11,-90⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨-1,-50⟩ ⟨0,0⟩ ⟨82,-20⟩ 4)))
private theorem c_29 : checkTwoVarTree false (-1032192) (106496) (16384) (8192) (573440) (-860160) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,28⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨0,0⟩ 7) (.leaf ⟨-3,-81⟩ ⟨0,0⟩ ⟨130,-32⟩ 4)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨108,8⟩ ⟨0,0⟩ 5) (.leaf ⟨-3,-79⟩ ⟨0,0⟩ ⟨120,-8⟩ 3))))
private theorem c_30 : checkTwoVarTree false (-1032192) (122880) (16384) (8192) (573440) (-860160) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (573440) (-860160) (16384) (8192) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.leaf ⟨-1,-90⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) .skip)
private theorem c_32 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (573440) (-860160) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (573440) (-860160) (16384) (8192) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (573440) (-860160) (16384) (8192) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitY3 t_27 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (573440) (-868352) (16384) (16384) t_35 = true := combine_splitY3 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitX3 t_26 t_35
private theorem c_36 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (557056) (-868352) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_26 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (557056) (-868352) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (557056) (-868352) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_11 t_38
private theorem c_39 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (557056) (-868352) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_11 c_38
private def t_40 : TwoVarTree := .splitY3 t_2 t_39
private theorem c_40 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (557056) (-884736) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_2 c_39
private def t_41 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨8,-67⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨7,-66⟩ ⟨0,0⟩ ⟨130,-8⟩ 5) .skip) (.splitX2 (.leaf ⟨19,-66⟩ ⟨0,0⟩ ⟨128,14⟩ 4) .skip))) .skip) .skip)))
private theorem c_41 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (622592) (-884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (589824) (-884736) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (589824) (-884736) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (589824) (-884736) (65536) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.leaf ⟨-5,-68⟩ ⟨0,0⟩ ⟨132,-12⟩ 5)
private theorem c_45 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (540672) (-909312) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,32⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-13,-82⟩ ⟨0,0⟩ ⟨130,-10⟩ 3) (.leaf ⟨2,-16⟩ ⟨0,0⟩ ⟨28,1⟩ 3)) (.splitX3 (.leaf ⟨-11,-78⟩ ⟨0,0⟩ ⟨122,-8⟩ 3) (.leaf ⟨20,-79⟩ ⟨0,0⟩ ⟨140,18⟩ 3))))
private theorem c_46 : checkTwoVarTree false (-1032192) (139264) (16384) (8192) (540672) (-892928) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-13,-89⟩ ⟨0,0⟩ ⟨138,-14⟩ 3) (.leaf ⟨15,-79⟩ ⟨0,0⟩ ⟨136,12⟩ 3)) (.splitX3 (.leaf ⟨-11,-67⟩ ⟨0,0⟩ ⟨102,-6⟩ 3) (.leaf ⟨7,-79⟩ ⟨0,0⟩ ⟨128,16⟩ 2))))
private theorem c_47 : checkTwoVarTree false (-1032192) (155648) (16384) (8192) (540672) (-892928) (16384) (8192) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (540672) (-892928) (16384) (8192) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.leaf ⟨-8,-85⟩ ⟨0,0⟩ ⟨132,-12⟩ 4) .skip)
private theorem c_49 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (540672) (-892928) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (540672) (-892928) (16384) (8192) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_45 t_50
private theorem c_51 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (540672) (-901120) (16384) (16384) t_51 = true := combine_splitY3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-18⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨2,-67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-20⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨80,26⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨80,30⟩ ⟨0,0⟩ 4)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨94,24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨80,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨80,36⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (540672) (-901120) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 .skip (.leaf ⟨4,-47⟩ ⟨0,0⟩ ⟨64,0⟩ 4))
private theorem c_53 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (540672) (-901120) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (540672) (-901120) (16384) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_51 t_54
private theorem c_55 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (540672) (-901120) (16384) (16384) t_55 = true := combine_splitY2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitY3 .skip (.leaf ⟨15,-66⟩ ⟨0,0⟩ ⟨128,10⟩ 4))
private theorem c_56 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (573440) (-901120) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (557056) (-901120) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (557056) (-901120) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (557056) (-901120) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨108,-4⟩ ⟨-1,-1⟩ 6) (.leaf ⟨-1,1⟩ ⟨110,0⟩ ⟨-1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨108,-2⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨13,-68⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.splitY3 .skip (.leaf ⟨8,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip))
private theorem c_60 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (557056) (-901120) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,56⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,54⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_61 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (557056) (-901120) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 3) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-2,-23⟩ ⟨0,0⟩ ⟨32,-4⟩ 6)))) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨7,-46⟩ ⟨0,0⟩ ⟨64,7⟩ 6)) (.leaf ⟨-1,1⟩ ⟨124,-32⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,26⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_62 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (557056) (-901120) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (557056) (-901120) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (557056) (-901120) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (557056) (-901120) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (557056) (-901120) (32768) (16384) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_59 t_66
private theorem c_67 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (557056) (-901120) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,24⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,-89⟩ ⟨0,0⟩ ⟨128,-2⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,8⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,-91⟩ ⟨0,0⟩ ⟨130,-2⟩ 3)) (.leaf ⟨-1,1⟩ ⟨124,22⟩ ⟨0,0⟩ 3))))
private theorem c_68 : checkTwoVarTree false (-1032192) (139264) (16384) (8192) (540672) (-868352) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,12⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨17,-78⟩ ⟨0,0⟩ ⟨136,10⟩ 4) (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,-79⟩ ⟨0,0⟩ ⟨120,-12⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨31,-85⟩ ⟨0,0⟩ ⟨148,20⟩ 3) (.leaf ⟨19,-63⟩ ⟨0,0⟩ ⟨120,4⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,34⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,-94⟩ ⟨0,0⟩ ⟨144,-26⟩ 3)))))
private theorem c_69 : checkTwoVarTree false (-1032192) (139264) (16384) (8192) (573440) (-868352) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree false (-1032192) (139264) (16384) (8192) (557056) (-868352) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨116,24⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨96,-8⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨124,-14⟩ ⟨0,0⟩ 5)))
private theorem c_71 : checkTwoVarTree false (-1032192) (155648) (16384) (8192) (540672) (-868352) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨39,-77⟩ ⟨0,0⟩ ⟨140,28⟩ 3) (.leaf ⟨27,-65⟩ ⟨0,0⟩ ⟨130,8⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨124,2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,24⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨-1,1⟩ ⟨120,-12⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨118,-18⟩ ⟨0,0⟩ 5))))
private theorem c_72 : checkTwoVarTree false (-1032192) (155648) (16384) (8192) (573440) (-868352) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-1032192) (155648) (16384) (8192) (557056) (-868352) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (557056) (-868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨108,26⟩ ⟨0,0⟩ ⟨-34,143⟩ 3) (.leaf ⟨96,16⟩ ⟨0,0⟩ ⟨-9,141⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-13,127⟩ 3)) (.splitY3 .skip (.splitX3 (.leaf ⟨11,-89⟩ ⟨0,0⟩ ⟨128,-12⟩ 4) (.leaf ⟨92,-4⟩ ⟨0,0⟩ ⟨29,139⟩ 4))))
private theorem c_75 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (557056) (-868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (557056) (-868352) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨118,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨94,-26⟩ ⟨-1,-1⟩ 6) (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-18⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨80,32⟩ ⟨0,0⟩ 4))))
private theorem c_77 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (557056) (-868352) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨24,-89⟩ ⟨0,0⟩ ⟨112,32⟩ 3) (.leaf ⟨104,2⟩ ⟨0,0⟩ ⟨-3,142⟩ 3)) (.leaf ⟨-6,-71⟩ ⟨0,0⟩ ⟨80,-8⟩ 5))
private theorem c_78 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (540672) (-868352) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨78,20⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨48,32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-1,0⟩ ⟨80,22⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨80,20⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,-12⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨80,30⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨-6,143⟩ 3) .skip) (.leaf ⟨112,14⟩ ⟨0,0⟩ ⟨-5,127⟩ 5)))
private theorem c_79 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (540672) (-868352) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (540672) (-868352) (16384) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,-92⟩ ⟨0,0⟩ ⟨144,-16⟩ 4) .skip) (.splitX3 (.leaf ⟨35,-88⟩ ⟨0,0⟩ ⟨128,22⟩ 4) (.leaf ⟨-2,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_81 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (573440) (-868352) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (557056) (-868352) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_77 t_82
private theorem c_83 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (557056) (-868352) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitY2 t_76 t_83
private theorem c_84 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (557056) (-868352) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-11,128⟩ 6)) .skip)
private theorem c_85 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (557056) (-868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (557056) (-868352) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨108,-8⟩ ⟨-1,-1⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨102,32⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨96,46⟩ ⟨0,0⟩ 5)))
private theorem c_87 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (557056) (-868352) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,18⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-8⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨15,-52⟩ ⟨0,0⟩ ⟨64,16⟩ 3) .skip) (.leaf ⟨25,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨112,18⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.splitX3 (.leaf ⟨56,10⟩ ⟨0,0⟩ ⟨-5,72⟩ 3) .skip))))
private theorem c_88 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (557056) (-868352) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨126,-4⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,12⟩ ⟨0,0⟩ 5) (.leaf ⟨17,-46⟩ ⟨0,0⟩ ⟨66,8⟩ 4)) (.leaf ⟨-1,1⟩ ⟨118,-4⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,-22⟩ ⟨0,0⟩ ⟨32,4⟩ 4)) (.leaf ⟨-1,1⟩ ⟨124,-2⟩ ⟨0,0⟩ 3))))
private theorem c_89 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (540672) (-868352) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,18⟩ ⟨0,0⟩ 7) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨110,-6⟩ ⟨0,0⟩ 6) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,22⟩ ⟨0,0⟩ 5) .skip))))
private theorem c_90 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (573440) (-868352) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (557056) (-868352) (32768) (16384) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_88 t_91
private theorem c_92 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (557056) (-868352) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := .splitX2 t_87 t_92
private theorem c_93 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (557056) (-868352) (32768) (16384) t_93 = true := combine_splitX2 (by decide) c_87 c_92
private def t_94 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨110,46⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_94 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (557056) (-868352) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨126,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,-24⟩ ⟨0,0⟩ ⟨34,4⟩ 4)) (.leaf ⟨-1,1⟩ ⟨96,-8⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨124,-12⟩ ⟨0,0⟩ 8)))
private theorem c_95 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (540672) (-868352) (16384) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨122,8⟩ ⟨0,0⟩ 3) (.leaf ⟨11,-95⟩ ⟨0,0⟩ ⟨128,2⟩ 3))) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-14⟩ ⟨0,0⟩ 7))))
private theorem c_96 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (573440) (-868352) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (557056) (-868352) (32768) (16384) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨124,-40⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨126,-36⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,30⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-36⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 4))))
private theorem c_98 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (557056) (-868352) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (557056) (-868352) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_94 t_99
private theorem c_100 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (557056) (-868352) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_94 c_99
private def t_101 : TwoVarTree := .splitY2 t_93 t_100
private theorem c_101 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (557056) (-868352) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_93 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨112,20⟩ ⟨0,0⟩ ⟨-18,127⟩ 3) .skip) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-11,127⟩ 6) (.splitX2 (.leaf ⟨8,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip))) .skip)
private theorem c_102 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (557056) (-868352) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (557056) (-868352) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_86 t_103
private theorem c_104 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (557056) (-868352) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_86 c_103
private def t_105 : TwoVarTree := .splitY3 t_67 t_104
private theorem c_105 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (557056) (-884736) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_67 c_104
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (622592) (-901120) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 .skip (.splitX2 (.leaf ⟨7,-61⟩ ⟨0,0⟩ ⟨108,0⟩ 4) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨122,12⟩ ⟨-1,-2⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-38⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨80,20⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-10⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨0,0⟩ 4))) .skip)) .skip) .skip)
private theorem c_107 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (622592) (-868352) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨96,-18⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 5) .skip)) (.splitX3 (.splitY3 .skip (.leaf ⟨17,-80⟩ ⟨0,0⟩ ⟨128,8⟩ 4)) .skip)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-10⟩ ⟨0,-1⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-30⟩ ⟨-1,-1⟩ 3) .skip) .skip)))) .skip)
private theorem c_108 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (622592) (-868352) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (622592) (-868352) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY3 t_106 t_109
private theorem c_110 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (622592) (-884736) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_106 c_109
private def t_111 : TwoVarTree := .splitX3 t_105 t_110
private theorem c_111 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (589824) (-884736) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_105 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (589824) (-884736) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (589824) (-884736) (65536) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY2 t_44 t_113
private theorem c_114 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (589824) (-884736) (65536) (32768) t_114 = true := combine_splitY2 (by decide) c_44 c_113

def s2_tree_32 : TwoVarTree := t_114
theorem s2_cert_32 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (589824) (-884736) (65536) (32768) s2_tree_32 = true := c_114

end DualSmale
