import Pure13L101C0
import Pure13L101C228
import Pure13L101C233
import Pure13L101C242
import Pure13L101C249
import Pure13L101C263
import Pure13L101C264
import Pure13L101C293
import Pure13L101C300
import Pure13L101C303
import Pure13L101C304
import Pure13L101C311
import Pure13L101C317
import Pure13L101C318
import Pure13L101C343
import Pure13L101C351
import Pure13L101C352
import Pure13L101C353
import Pure13L101C354
import Pure13L101C362
import Pure13L101C368
import Pure13L101C369
import Pure13L101C394
import Pure13L101C402
import Pure13L101C403
import Pure13L101C404
import Pure13L101C405
import Pure13L101C414
import Pure13L101C419
import Pure13L101C420
import Pure13L101C447
import Pure13L101C454
import Pure13L101C455
import Pure13L101C456
import Pure13L101C457
import Pure13L101C461
import Pure13L101C462
import Pure13L101C468
import Pure13L101C478
import Pure13L101C486
import Pure13L101C494
import Pure13L101C495
import Pure13L101C496
import Pure13L101C497
import Pure13L101C517
import Pure13L101C539
import Pure13L101C775
import Pure13L101C1179
import Pure13L101C1182
import Pure13L101C1193
import Pure13L101C1250
import Pure13L101C1267
import Pure13L101C1326
import Pure13L101C1342
import Pure13L101C1397
import Pure13L101C1410
import Pure13L101C1455
import Pure13L101C1470
import Pure13L101C1881
import Pure13L101C2077
import Pure13L101C2078
import Pure13L101C2084
import Pure13L101C2085
import Pure13L101C2092
import Pure13L101C2098
import Pure13L101C2104
import Pure13L101C2105
import Pure13L101C2106
import Pure13L101C2107
import Pure13L101C2117
import Pure13L101C2130
import Pure13L101C2132
import Pure13L101C2133
import Pure13L101C2145
import Pure13L101C2156
import Pure13L101C2159
import Pure13L101C2160
import Pure13L101C2161
import Pure13L101C2162

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9 : Forces 13 101 3 [1,2,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine advance 0 2 ?_ step80
  decide +kernel

theorem step101 : Forces 13 101 4 [1,0,0,2,0,0,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step472⟩, step473⟩, True.intro⟩, step474⟩, step475⟩, step476⟩, step477⟩, step478⟩, step479⟩, True.intro⟩, step480⟩
  decide +kernel

theorem step102 : Forces 13 101 4 [1,0,0,2,0,0,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step482⟩, step483⟩, True.intro⟩, step484⟩, step485⟩, step486⟩, step487⟩, step488⟩, step489⟩, step490⟩, True.intro⟩
  decide +kernel

theorem step112 : Forces 13 101 4 [1,0,0,0,2,0,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step533⟩, step534⟩, step535⟩, True.intro⟩, step536⟩, step537⟩, step538⟩, step539⟩, step540⟩, True.intro⟩, step541⟩
  decide +kernel

theorem step551 : Forces 13 101 5 [1,0,0,0,2,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step1859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1860⟩, step1861⟩, step1862⟩, True.intro⟩, step1863⟩, step1864⟩, step1865⟩, step1866⟩, step1867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step602 : Forces 13 101 5 [1,0,0,0,0,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step1951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1952⟩, step1953⟩, step1954⟩, step1955⟩, True.intro⟩, step1956⟩, step1957⟩, step1958⟩, step1959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step612 : Forces 13 101 5 [1,0,0,0,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step2006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2007⟩, step2008⟩, step2009⟩, step2010⟩, True.intro⟩, step2011⟩, step2012⟩, step2013⟩, step2014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step663 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step2098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2099⟩, step2100⟩, step2101⟩, step2102⟩, step2103⟩, True.intro⟩, step2104⟩, step2105⟩, step2106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step673 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step2153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2154⟩, step2155⟩, step2156⟩, step2157⟩, step2158⟩, True.intro⟩, step2159⟩, step2160⟩, step2161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step714 : Forces 13 101 5 [1,0,0,0,0,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step2227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2228⟩, step2229⟩, step2230⟩, step2231⟩, step2232⟩, step2233⟩, True.intro⟩, step2234⟩, step2235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step724 : Forces 13 101 5 [1,0,0,0,0,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step2282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2283⟩, step2284⟩, step2285⟩, step2286⟩, step2287⟩, step2288⟩, True.intro⟩, step2289⟩, step2290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156 : Forces 13 101 4 [1,0,0,0,0,0,0,0,2,0,3,0] [] Required := by
  refine splitGap ?_ step766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step767⟩, step768⟩, step769⟩, step770⟩, step771⟩, step772⟩, step773⟩, True.intro⟩, step774⟩, True.intro⟩, step775⟩
  decide +kernel

theorem step157 : Forces 13 101 4 [1,0,0,0,0,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step777⟩, step778⟩, step779⟩, step780⟩, step781⟩, step782⟩, step783⟩, True.intro⟩, step784⟩, step785⟩, True.intro⟩
  decide +kernel

theorem step17 : Forces 13 101 3 [1,0,0,0,0,0,0,0,0,2,0,0] [] Required := by
  refine splitGap ?_ step158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step159⟩, step160⟩, step161⟩, step162⟩, step163⟩, step164⟩, step165⟩, step166⟩, True.intro⟩, step167⟩, step168⟩
  decide +kernel

theorem step827 : Forces 13 101 5 [1,3,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2486⟩, step2487⟩, step2488⟩, step2489⟩, step2490⟩, step2491⟩, step2492⟩, step2493⟩, True.intro⟩, step2494⟩
  decide +kernel

theorem step901 : Forces 13 101 5 [1,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step2781
  decide +kernel

theorem step902 : Forces 13 101 5 [1,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step2782
  decide +kernel

theorem step903 : Forces 13 101 5 [1,0,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step2783
  decide +kernel

theorem step904 : Forces 13 101 5 [1,0,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step2784
  decide +kernel

theorem step905 : Forces 13 101 5 [1,0,0,0,0,0,0,4,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step2785
  decide +kernel

theorem step908 : Forces 13 101 5 [1,3,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step2787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2788⟩, step2789⟩, step2790⟩, step2791⟩, step2792⟩, step2793⟩, step2794⟩, step2795⟩, step2796⟩, True.intro⟩
  decide +kernel

theorem step930 : Forces 13 101 5 [1,4,0,0,3,0,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step2915
  decide +kernel

theorem step938 : Forces 13 101 5 [1,0,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step2970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2971⟩, step2972⟩, step2973⟩, True.intro⟩, step2974⟩, step2975⟩, step2976⟩, step2977⟩, step2978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step940 : Forces 13 101 5 [1,4,0,0,0,3,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step2979
  decide +kernel

theorem step948 : Forces 13 101 5 [1,0,0,0,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3044⟩, step3045⟩, step3046⟩, step3047⟩, True.intro⟩, step3048⟩, step3049⟩, step3050⟩, step3051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step950 : Forces 13 101 5 [1,4,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step3052
  decide +kernel

theorem step958 : Forces 13 101 5 [1,0,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3117⟩, step3118⟩, step3119⟩, step3120⟩, step3121⟩, True.intro⟩, step3122⟩, step3123⟩, step3124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step960 : Forces 13 101 5 [1,4,0,0,0,0,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step3125
  decide +kernel

theorem step968 : Forces 13 101 5 [1,0,0,0,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step3180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3181⟩, step3182⟩, step3183⟩, step3184⟩, step3185⟩, step3186⟩, True.intro⟩, step3187⟩, step3188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step970 : Forces 13 101 5 [1,4,0,0,0,0,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step3189
  decide +kernel

theorem step978 : Forces 13 101 5 [1,0,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step3235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3236⟩, step3237⟩, step3238⟩, step3239⟩, step3240⟩, step3241⟩, step3242⟩, True.intro⟩, step3243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step992 : Forces 13 101 5 [1,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3309
  decide +kernel

theorem step993 : Forces 13 101 5 [1,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3310
  decide +kernel

theorem step994 : Forces 13 101 5 [1,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3311
  decide +kernel

theorem step995 : Forces 13 101 5 [1,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3312
  decide +kernel

theorem step996 : Forces 13 101 5 [1,0,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3313
  decide +kernel

theorem step997 : Forces 13 101 5 [1,0,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3314
  decide +kernel

theorem step21 : Forces 13 101 3 [2,1,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine advance 0 2 ?_ step191
  decide +kernel

theorem step237 : Forces 13 101 4 [3,1,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine advance 0 2 ?_ step1050
  decide +kernel

theorem step1061 : Forces 13 101 5 [3,1,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3442⟩, step3443⟩, step3444⟩, step3445⟩, step3446⟩, step3447⟩, step3448⟩, step3449⟩, step3450⟩, True.intro⟩
  decide +kernel

theorem step257 : Forces 13 101 4 [0,1,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1133⟩, True.intro⟩, step1134⟩, step1135⟩, step1136⟩, step1137⟩, step1138⟩, step1139⟩, step1140⟩, step1141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45 : Forces 13 101 3 [2,0,0,1,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step281⟩, step282⟩, True.intro⟩, step283⟩, step284⟩, step285⟩, step286⟩, step287⟩, step288⟩, step289⟩, step290⟩
  decide +kernel

theorem step55 : Forces 13 101 3 [0,0,0,1,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step292⟩, step293⟩, step294⟩, True.intro⟩, step295⟩, step296⟩, step297⟩, step298⟩, step299⟩, step300⟩, step301⟩, True.intro⟩
  decide +kernel

theorem step57 : Forces 13 101 3 [2,0,0,0,1,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step303⟩, step304⟩, step305⟩, True.intro⟩, step306⟩, step307⟩, step308⟩, step309⟩, step310⟩, step311⟩, step312⟩
  decide +kernel

theorem step67 : Forces 13 101 3 [0,0,0,0,1,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step325⟩, step326⟩, step327⟩, step328⟩, True.intro⟩, step329⟩, step330⟩, step331⟩, step332⟩, step333⟩, step334⟩, True.intro⟩
  decide +kernel

theorem step69 : Forces 13 101 3 [2,0,0,0,0,1,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step336⟩, step337⟩, step338⟩, step339⟩, True.intro⟩, step340⟩, step341⟩, step342⟩, step343⟩, step344⟩, step345⟩
  decide +kernel

theorem step79 : Forces 13 101 3 [0,0,0,0,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step369⟩, step370⟩, step371⟩, step372⟩, step373⟩, True.intro⟩, step374⟩, step375⟩, step376⟩, step377⟩, step378⟩, True.intro⟩
  decide +kernel

end Pure13L101
