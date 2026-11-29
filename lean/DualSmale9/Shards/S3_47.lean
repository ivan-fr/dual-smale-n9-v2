import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-917504) (131072) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_1 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-983040) (32768) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨14,-7⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨159,109⟩ ⟨80,0⟩ 5) (.leaf ⟨0,0⟩ ⟨72,-8⟩ ⟨12,-7⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨72,-10⟩ ⟨19,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨12,-7⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_2 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-983040) (98304) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-983040) (65536) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 6))
private theorem c_4 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-983040) (65536) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-983040) (65536) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_6 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-851968) (65536) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-917504) (65536) (131072) (65536) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2)))
private theorem c_8 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-983040) (163840) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leafQ3 4) (.leafQ3 2)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨165,130⟩ ⟨80,16⟩ 5) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨69,-43⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨27,1⟩ ⟨9,-7⟩ 4)) (.leafQ3 3)))) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-983040) (163840) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-983040) (163840) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 6)))
private theorem c_11 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-983040) (229376) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-983040) (196608) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_13 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-851968) (196608) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-917504) (196608) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-917504) (131072) (131072) (131072) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨156,-16⟩ ⟨23,-17⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)
private theorem c_16 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-983040) (65536) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.leaf ⟨132,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_17 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-983040) (32768) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨39,-27⟩ 3) (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨23,-17⟩ 2))) (.leaf ⟨112,-34⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨20,-19⟩ 8) (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨21,-18⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_18 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-983040) (98304) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-983040) (65536) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-983040) (65536) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_21 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-851968) (65536) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-917504) (65536) (131072) (65536) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨14,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2))) .skip)
private theorem c_23 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-983040) (196608) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨72,-4⟩ ⟨12,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨23,-15⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨136,-6⟩ ⟨52,-49⟩ 4) (.leaf ⟨0,0⟩ ⟨130,4⟩ ⟨39,-28⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨57,-31⟩ 3) (.leaf ⟨0,0⟩ ⟨13,0⟩ ⟨4,-2⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_24 : checkTwoVarTree true (-819200) (606208) (32768) (16384) (-983040) (163840) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨52,-23⟩ 3) (.leafQ3 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨181,91⟩ ⟨96,0⟩ 7) (.leafQ3 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3)))
private theorem c_25 : checkTwoVarTree true (-819200) (606208) (32768) (16384) (-983040) (229376) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-819200) (606208) (32768) (16384) (-983040) (196608) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨11,-8⟩ 5) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨149,148⟩ ⟨96,0⟩ 3) (.leaf ⟨0,0⟩ ⟨94,-4⟩ ⟨21,-18⟩ 3)) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨38,-29⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_27 : checkTwoVarTree true (-819200) (638976) (32768) (16384) (-983040) (163840) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨41,-26⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-819200) (638976) (32768) (16384) (-983040) (229376) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-819200) (638976) (32768) (16384) (-983040) (196608) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-983040) (196608) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-983040) (196608) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_32 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-851968) (196608) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-917504) (196608) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_22 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-917504) (131072) (131072) (131072) t_34 = true := combine_splitY3 (by decide) c_22 c_33
private def t_35 : TwoVarTree := .splitY2 t_15 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-917504) (131072) (131072) (131072) t_35 = true := combine_splitY2 (by decide) c_15 c_34
private def t_36 : TwoVarTree := .splitX2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-917504) (131072) (131072) (131072) t_36 = true := combine_splitX2 (by decide) c_0 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-655360) (131072) (131072) (131072) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-786432) (131072) (262144) (131072) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-917504) (393216) (131072) (131072) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.leafQ3 5))
private theorem c_40 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-1015808) (294912) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2) (.leafQ3 7))) (.splitY2 (.leafQ3 2) (.leafQ3 5)))
private theorem c_41 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-950272) (294912) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-983040) (294912) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_43 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-983040) (360448) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-983040) (327680) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-3⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))))
private theorem c_45 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-851968) (327680) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-917504) (327680) (131072) (65536) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 2)))
private theorem c_47 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-983040) (458752) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_48 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-851968) (458752) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-917504) (458752) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-917504) (393216) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitX2 t_39 t_50
private theorem c_51 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-917504) (393216) (131072) (131072) t_51 = true := combine_splitX2 (by decide) c_39 c_50
private def t_52 : TwoVarTree := (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-655360) (393216) (131072) (131072) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-786432) (393216) (262144) (131072) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_38 t_53
private theorem c_54 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-786432) (262144) (262144) (262144) t_54 = true := combine_splitY3 (by decide) c_38 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-917504) (131072) (131072) (131072) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,-6⟩ ⟨31,-35⟩ 3) (.leaf ⟨0,0⟩ ⟨112,6⟩ ⟨22,-19⟩ 2)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨19,-20⟩ 8) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨5,-5⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_56 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-983040) (65536) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_57 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-851968) (65536) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-917504) (65536) (131072) (65536) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (-983040) (196608) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨22,-17⟩ 5) (.leaf ⟨0,0⟩ ⟨108,-8⟩ ⟨23,-16⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3)))
private theorem c_60 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (-983040) (196608) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨134,-12⟩ ⟨22,-19⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2)))
private theorem c_61 : checkTwoVarTree true (-819200) (704512) (32768) (16384) (-983040) (196608) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-983040) (196608) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-983040) (196608) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_64 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-851968) (196608) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-917504) (196608) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_58 t_65
private theorem c_66 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-917504) (131072) (131072) (131072) t_66 = true := combine_splitY3 (by decide) c_58 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-917504) (131072) (131072) (131072) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-917504) (131072) (131072) (131072) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_55 t_68
private theorem c_69 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-917504) (131072) (131072) (131072) t_69 = true := combine_splitX2 (by decide) c_55 c_68
private def t_70 : TwoVarTree := .skip
private theorem c_70 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-655360) (131072) (131072) (131072) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-786432) (131072) (262144) (131072) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-917504) (393216) (131072) (131072) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (-983040) (327680) (65536) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨87,-40⟩ 2) (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨59,-25⟩ 3))) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨3,-1⟩ 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_74 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (-983040) (327680) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2)))
private theorem c_75 : checkTwoVarTree true (-819200) (704512) (32768) (16384) (-983040) (327680) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-983040) (327680) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-983040) (327680) (65536) (65536) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_78 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-851968) (327680) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-917504) (327680) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leafQ3 4)) (.splitX2 .skip (.splitX3 .skip (.leafQ3 2)))) (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-2⟩ 2)))))
private theorem c_80 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-917504) (458752) (131072) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-917504) (393216) (131072) (131072) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-917504) (393216) (131072) (131072) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-917504) (393216) (131072) (131072) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_72 t_83
private theorem c_84 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-917504) (393216) (131072) (131072) t_84 = true := combine_splitX2 (by decide) c_72 c_83
private def t_85 : TwoVarTree := (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_85 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-655360) (393216) (131072) (131072) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-786432) (393216) (262144) (131072) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY3 t_71 t_86
private theorem c_87 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-786432) (262144) (262144) (262144) t_87 = true := combine_splitY3 (by decide) c_71 c_86
private def t_88 : TwoVarTree := .splitY2 t_54 t_87
private theorem c_88 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-786432) (262144) (262144) (262144) t_88 = true := combine_splitY2 (by decide) c_54 c_87

def s3_tree_47 : TwoVarTree := t_88
theorem s3_cert_47 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-786432) (262144) (262144) (262144) s3_tree_47 = true := c_88

end DualSmale
