import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_0 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨144,28⟩ ⟨-1,0⟩ ⟨-4,-7⟩ 3)
private theorem c_1 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (868352) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,16⟩ ⟨-1,0⟩ ⟨-1,-14⟩ 2) (.splitY3 (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨-11,-125⟩ 3) (.leaf ⟨-3,128⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.leaf ⟨128,2⟩ ⟨-1,0⟩ ⟨-6,-13⟩ 3) (.splitY3 (.leaf ⟨-1,136⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨56,-8⟩ ⟨0,0⟩ ⟨-5,-64⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (294912) (901120) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-50⟩ 2) (.splitY2 (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨-1,46⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨43,121⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,64⟩ ⟨0,0⟩ ⟨64,0⟩ 8)))
private theorem c_3 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (294912) (901120) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (901120) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (884736) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨-1,-84⟩ 3) (.splitY3 (.leaf ⟨51,0⟩ ⟨0,0⟩ ⟨2,-42⟩ 2) (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨5,-120⟩ 3))))
private theorem c_6 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (360448) (868352) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨126,-8⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨92,2⟩ ⟨-1,2⟩ 2) (.leaf ⟨-1,-1⟩ ⟨122,2⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_7 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (360448) (868352) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨92,4⟩ ⟨-1,2⟩ 2) (.leaf ⟨-1,-1⟩ ⟨122,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨-2,1⟩ ⟨124,-90⟩ ⟨0,3⟩ 3) (.leaf ⟨-1,-1⟩ ⟨122,8⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (360448) (868352) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (360448) (868352) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.leaf ⟨38,0⟩ ⟨0,0⟩ ⟨0,-33⟩ 4) (.splitY3 (.leaf ⟨9,138⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨7,118⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (360448) (868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (360448) (868352) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (868352) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨120,8⟩ ⟨0,0⟩ ⟨1,-128⟩ 3) (.leaf ⟨112,18⟩ ⟨0,0⟩ ⟨13,-144⟩ 3)) (.splitY3 (.leaf ⟨0,56⟩ ⟨0,0⟩ ⟨65,0⟩ 3) (.leaf ⟨5,88⟩ ⟨0,0⟩ ⟨118,-8⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨-3,-128⟩ 3) (.leaf ⟨104,6⟩ ⟨0,0⟩ ⟨-3,-128⟩ 3)) (.splitY3 (.leaf ⟨57,0⟩ ⟨0,0⟩ ⟨2,-64⟩ 3) (.leaf ⟨-5,114⟩ ⟨0,0⟩ ⟨148,4⟩ 4))))
private theorem c_13 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (360448) (901120) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 5) (.splitY3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨3,-144⟩ 3) (.leaf ⟨1,78⟩ ⟨0,0⟩ ⟨114,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3) (.leaf ⟨-9,45⟩ ⟨0,0⟩ ⟨64,4⟩ 5)) (.splitY3 (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨5,-158⟩ 3) (.leaf ⟨-1,90⟩ ⟨0,0⟩ ⟨130,0⟩ 5))))
private theorem c_14 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (360448) (901120) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (901120) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX3 t_5 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (327680) (884736) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_5 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨48,119⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨98,0⟩ ⟨0,0⟩ ⟨1,-83⟩ 3) (.splitY3 (.leaf ⟨6,141⟩ ⟨0,0⟩ ⟨128,2⟩ 2) .skip)) .skip)) .skip))
private theorem c_18 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (327680) (884736) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (327680) (884736) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_20 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨43,121⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨29,88⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨-5,-80⟩ 3) (.leaf ⟨-1,47⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))
private theorem c_21 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (294912) (901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,2⟩ 4) (.leaf ⟨-4,14⟩ ⟨1,0⟩ ⟨158,30⟩ 4)) (.leaf ⟨4,11⟩ ⟨0,0⟩ ⟨16,0⟩ 5))) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,-16⟩ 5))
private theorem c_22 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (294912) (901120) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (294912) (901120) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨43,121⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨15,45⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitY3 (.leaf ⟨48,-2⟩ ⟨0,0⟩ ⟨-5,-66⟩ 3) (.leaf ⟨-2,79⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨32,89⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨-1,93⟩ ⟨0,0⟩ ⟨126,-2⟩ 3) (.leaf ⟨-1,82⟩ ⟨0,0⟩ ⟨130,0⟩ 3))))
private theorem c_24 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (294912) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (901120) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_20 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (884736) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_20 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-2,63⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 5)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-63⟩ 5) (.splitY3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 2) (.leaf ⟨20,0⟩ ⟨0,0⟩ ⟨1,-24⟩ 3))))
private theorem c_27 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (360448) (868352) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-128⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,-64⟩ 4)) (.splitX3 (.leaf ⟨-16,127⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 5)))
private theorem c_28 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (360448) (868352) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (868352) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨-3,-144⟩ 3) (.leaf ⟨104,4⟩ ⟨0,0⟩ ⟨-1,-168⟩ 4)) (.splitY3 (.leaf ⟨-1,23⟩ ⟨0,0⟩ ⟨33,1⟩ 4) (.leaf ⟨-3,78⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨-11,102⟩ ⟨0,0⟩ ⟨136,4⟩ 3) (.leaf ⟨-2,77⟩ ⟨0,0⟩ ⟨120,-4⟩ 4)) (.splitY3 (.leaf ⟨1,92⟩ ⟨0,0⟩ ⟨128,4⟩ 4) (.leaf ⟨-1,94⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (360448) (901120) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-9,46⟩ ⟨0,0⟩ ⟨72,10⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3)) (.splitY3 (.leaf ⟨-1,74⟩ ⟨0,0⟩ ⟨118,2⟩ 4) (.splitY2 (.leaf ⟨-1,39⟩ ⟨0,0⟩ ⟨72,0⟩ 5) (.leaf ⟨-2,63⟩ ⟨0,0⟩ ⟨120,-6⟩ 5))))
private theorem c_31 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (360448) (901120) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,78⟩ ⟨0,0⟩ ⟨116,-2⟩ 3) (.leaf ⟨-6,47⟩ ⟨0,0⟩ ⟨84,8⟩ 6)) (.splitY3 (.leaf ⟨1,84⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-3,71⟩ ⟨0,0⟩ ⟨134,-2⟩ 6))))
private theorem c_32 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (360448) (901120) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (360448) (901120) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (901120) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY3 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (884736) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitX3 t_26 t_35
private theorem c_36 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (327680) (884736) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_26 c_35
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨48,119⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8) .skip)) .skip) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 4)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨49,118⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨17,44⟩ ⟨0,0⟩ ⟨64,0⟩ 7)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 4)) .skip)))
private theorem c_37 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (294912) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-13,135⟩ ⟨0,0⟩ ⟨128,16⟩ 5) (.splitY3 (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 5)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,92⟩ ⟨0,0⟩ ⟨132,-4⟩ 3) .skip) .skip) .skip)))
private theorem c_38 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (360448) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (327680) (884736) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (327680) (884736) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY2 t_19 t_40
private theorem c_41 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (884736) (65536) (32768) t_41 = true := combine_splitY2 (by decide) c_19 c_40
private def t_42 : TwoVarTree := .splitY3 t_0 t_41
private theorem c_42 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (851968) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_0 c_41

def s3_tree_28 : TwoVarTree := t_42
theorem s3_cert_28 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (851968) (65536) (65536) s3_tree_28 = true := c_42

end DualSmale
