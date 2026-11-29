import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-458752) (688128) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-458752) (753664) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨52,0⟩ ⟨25,-59⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-458752) (753664) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨64,0⟩ ⟨33,-55⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_4 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-458752) (753664) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨86,0⟩ ⟨57,-114⟩ ⟨0,0⟩ 4) (.leaf ⟨40,107⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨96,0⟩ ⟨72,-151⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨41,75⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,12⟩ ⟨66,0⟩ ⟨0,-1⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_5 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-458752) (753664) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-458752) (753664) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-458752) (753664) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-458752) (753664) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-458752) (720896) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_10 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-327680) (720896) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-393216) (720896) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_0 t_11
private theorem c_12 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-393216) (655360) (131072) (131072) t_12 = true := combine_splitY3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨80,-14⟩ ⟨85,-112⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨85,-95⟩ ⟨0,0⟩ 3) (.leaf ⟨21,18⟩ ⟨76,-2⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_13 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-393216) (655360) (131072) (131072) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-393216) (589824) (131072) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨71,-107⟩ ⟨0,0⟩ 2) (.leaf ⟨21,25⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨64,0⟩ ⟨37,-52⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨52,-16⟩ ⟨70,-155⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨20,20⟩ ⟨144,-16⟩ ⟨0,-1⟩ 6) (.leaf ⟨14,19⟩ ⟨130,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨71,-106⟩ ⟨0,0⟩ 2))))
private theorem c_15 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-458752) (720896) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨42,41⟩ ⟨130,4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 3) (.leaf ⟨23,19⟩ ⟨100,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨42,31⟩ ⟨140,-16⟩ ⟨0,0⟩ 1) (.leaf ⟨11,9⟩ ⟨84,0⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-458752) (720896) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-458752) (720896) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_18 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-327680) (720896) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-393216) (720896) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-393216) (655360) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitY2 t_13 t_20
private theorem c_21 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-393216) (655360) (131072) (131072) t_21 = true := combine_splitY2 (by decide) c_13 c_20
private def t_22 : TwoVarTree := .splitX2 t_12 t_21
private theorem c_22 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-393216) (655360) (131072) (131072) t_22 = true := combine_splitX2 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-131072) (655360) (131072) (131072) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-262144) (655360) (262144) (131072) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-393216) (589824) (131072) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_26 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-458752) (688128) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨41,-121⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨41,-123⟩ ⟨-11,-10⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨48,-2⟩ ⟨24,-67⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨12,29⟩ ⟨78,2⟩ ⟨1,-2⟩ 2))) (.splitY3 (.leaf ⟨25,67⟩ ⟨132,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨9,21⟩ ⟨70,-2⟩ ⟨0,-2⟩ 2)) (.leaf ⟨29,82⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_27 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-458752) (753664) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-458752) (720896) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_29 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-458752) (688128) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,79⟩ ⟨128,24⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨124,-12⟩ ⟨43,-166⟩ ⟨-11,-8⟩ 2))) (.splitY3 (.leaf ⟨11,28⟩ ⟨132,10⟩ ⟨1,-2⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨104,-8⟩ ⟨55,-183⟩ ⟨-12,-10⟩ 4) (.leaf ⟨23,33⟩ ⟨218,-18⟩ ⟨2,-4⟩ 2)) (.leaf ⟨4,7⟩ ⟨66,2⟩ ⟨0,-1⟩ 3))))
private theorem c_30 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-491520) (753664) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨18,59⟩ ⟨138,8⟩ ⟨0,0⟩ 3) (.leaf ⟨15,39⟩ ⟨208,36⟩ ⟨2,-4⟩ 4)) (.splitY3 (.leaf ⟨8,11⟩ ⟨96,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨29,56⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_31 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-491520) (753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-491520) (753664) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨40,-121⟩ ⟨0,0⟩ 2) (.leaf ⟨8,14⟩ ⟨96,0⟩ ⟨0,-1⟩ 3))
private theorem c_33 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-425984) (753664) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-458752) (753664) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_29 t_34
private theorem c_35 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-458752) (720896) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY2 t_28 t_35
private theorem c_36 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-458752) (720896) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_28 c_35
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨57,-114⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨11,19⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨36,53⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨21,34⟩ ⟨128,-16⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨30,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,36⟩ ⟨200,8⟩ ⟨0,0⟩ 4))))
private theorem c_37 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-458752) (720896) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨25,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,15⟩ ⟨160,8⟩ ⟨0,-1⟩ 3)) (.leaf ⟨11,21⟩ ⟨204,36⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨13,20⟩ ⟨164,8⟩ ⟨0,-1⟩ 2) (.leaf ⟨7,10⟩ ⟨104,12⟩ ⟨0,0⟩ 3))))
private theorem c_38 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-458752) (720896) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-458752) (720896) (65536) (65536) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-458752) (720896) (65536) (65536) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_41 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-327680) (720896) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-393216) (720896) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_25 t_42
private theorem c_43 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-393216) (655360) (131072) (131072) t_43 = true := combine_splitY3 (by decide) c_25 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-393216) (589824) (131072) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-458752) (688128) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨136,-8⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨7,21⟩ ⟨214,12⟩ ⟨1,-2⟩ 3) (.leaf ⟨6,19⟩ ⟨212,68⟩ ⟨0,-4⟩ 3)) (.leaf ⟨20,43⟩ ⟨122,-24⟩ ⟨0,0⟩ 4))) (.leaf ⟨17,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨16,23⟩ ⟨218,-12⟩ ⟨1,-2⟩ 2) (.leaf ⟨8,11⟩ ⟨184,0⟩ ⟨0,-1⟩ 4)))
private theorem c_46 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-491520) (753664) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2) (.leaf ⟨8,15⟩ ⟨140,4⟩ ⟨0,-1⟩ 2))
private theorem c_47 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-425984) (753664) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-458752) (753664) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-458752) (720896) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,23⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,11⟩ ⟨144,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨24,-1⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨18,37⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨2,10⟩ ⟨184,64⟩ ⟨0,-1⟩ 4)) (.leaf ⟨4,12⟩ ⟨200,72⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨8,11⟩ ⟨176,-16⟩ ⟨0,-1⟩ 2) (.leaf ⟨6,11⟩ ⟨176,16⟩ ⟨0,0⟩ 3))))
private theorem c_50 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-458752) (720896) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-458752) (720896) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨112,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨11,13⟩ ⟨184,-12⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,10⟩ ⟨116,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨52,-117⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨3,4⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,11⟩ ⟨152,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨8,7⟩ ⟨200,-36⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,12⟩ ⟨184,0⟩ ⟨0,0⟩ 2))))
private theorem c_52 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-458752) (720896) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-458752) (720896) (65536) (65536) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨43,-120⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨52,-117⟩ ⟨0,0⟩ 3))
private theorem c_54 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-327680) (720896) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-393216) (720896) (131072) (65536) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_44 t_55
private theorem c_56 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-393216) (655360) (131072) (131072) t_56 = true := combine_splitY3 (by decide) c_44 c_55
private def t_57 : TwoVarTree := .splitY2 t_43 t_56
private theorem c_57 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-393216) (655360) (131072) (131072) t_57 = true := combine_splitY2 (by decide) c_43 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-393216) (589824) (131072) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨10,22⟩ ⟨156,44⟩ ⟨0,-1⟩ 4) (.leaf ⟨4,5⟩ ⟨52,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,5⟩ ⟨42,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨21,22⟩ ⟨152,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨56,8⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2))))
private theorem c_59 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-458752) (720896) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.leaf ⟨11,10⟩ ⟨86,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_60 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-458752) (720896) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-458752) (720896) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX2 (.leaf ⟨32,0⟩ ⟨17,-27⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨128,0⟩ ⟨0,0⟩ 1))
private theorem c_62 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-327680) (720896) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-393216) (720896) (131072) (65536) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_58 t_63
private theorem c_64 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-393216) (655360) (131072) (131072) t_64 = true := combine_splitY3 (by decide) c_58 c_63
private def t_65 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨10,11⟩ ⟨184,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_65 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-393216) (655360) (131072) (131072) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-393216) (655360) (131072) (131072) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_57 t_66
private theorem c_67 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-393216) (655360) (131072) (131072) t_67 = true := combine_splitX2 (by decide) c_57 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-131072) (655360) (131072) (131072) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-262144) (655360) (262144) (131072) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_24 t_69
private theorem c_70 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-262144) (655360) (262144) (131072) t_70 = true := combine_splitY2 (by decide) c_24 c_69

def s3_tree_300 : TwoVarTree := t_70
theorem s3_cert_300 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-262144) (655360) (262144) (131072) s3_tree_300 = true := c_70

end DualSmale
