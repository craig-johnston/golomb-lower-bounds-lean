import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34257 : Forces 13 101 9 [1,0,3,0,6,0,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step132774 : Forces 13 101 11 [1,8,3,0,6,0,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step132775 : Forces 13 101 11 [1,8,3,10,6,0,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step376118 : Forces 13 101 14 [1,8,3,0,6,10,0,4,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376119 : Forces 13 101 14 [1,8,3,13,6,10,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step417476 : Forces 13 101 15 [1,8,3,0,6,10,13,4,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417477 : Forces 13 101 15 [1,8,3,14,6,10,13,4,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step438138 : Forces 13 101 16 [1,8,3,0,6,10,13,4,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438139 : Forces 13 101 16 [1,8,3,15,6,10,13,4,14,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438140 : Forces 13 101 16 [1,8,3,0,6,10,13,4,14,15,5,2] [] Required := by
  refine collision 4 7 8 10 29 ?_
  decide +kernel

theorem step417478 : Forces 13 101 15 [1,8,3,0,6,10,13,4,14,0,5,2] [] Required := by
  refine splitGap ?_ step438138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438141 : Forces 13 101 16 [1,8,3,0,6,10,13,4,0,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step438142 : Forces 13 101 16 [1,8,3,15,6,10,13,4,0,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step438143 : Forces 13 101 16 [1,8,3,0,6,10,13,4,15,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step417479 : Forces 13 101 15 [1,8,3,0,6,10,13,4,0,14,5,2] [] Required := by
  refine splitGap ?_ step438141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376120 : Forces 13 101 14 [1,8,3,0,6,10,13,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step417476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417478⟩, step417479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417480 : Forces 13 101 15 [1,8,3,0,6,10,0,4,13,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417481 : Forces 13 101 15 [1,8,3,14,6,10,0,4,13,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438144 : Forces 13 101 16 [1,8,3,0,6,10,14,4,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438145 : Forces 13 101 16 [1,8,3,15,6,10,14,4,13,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step438146 : Forces 13 101 16 [1,8,3,0,6,10,14,4,13,15,5,2] [] Required := by
  refine collision 5 8 8 10 28 ?_
  decide +kernel

theorem step417482 : Forces 13 101 15 [1,8,3,0,6,10,14,4,13,0,5,2] [] Required := by
  refine splitGap ?_ step438144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438147 : Forces 13 101 16 [1,8,3,0,6,10,0,4,13,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438148 : Forces 13 101 16 [1,8,3,15,6,10,0,4,13,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step438149 : Forces 13 101 16 [1,8,3,0,6,10,15,4,13,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step417483 : Forces 13 101 15 [1,8,3,0,6,10,0,4,13,14,5,2] [] Required := by
  refine splitGap ?_ step438147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438148⟩, True.intro⟩, True.intro⟩, step438149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376121 : Forces 13 101 14 [1,8,3,0,6,10,0,4,13,0,5,2] [] Required := by
  refine splitGap ?_ step417480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417481⟩, True.intro⟩, True.intro⟩, step417482⟩, True.intro⟩, True.intro⟩, step417483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376122 : Forces 13 101 14 [1,8,3,0,6,10,0,4,0,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step301469 : Forces 13 101 13 [1,8,3,0,6,10,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step376118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376119⟩, True.intro⟩, True.intro⟩, step376120⟩, True.intro⟩, step376121⟩, step376122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209160 : Forces 13 101 12 [1,8,3,0,6,10,0,4,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301469
  decide +kernel

theorem step132776 : Forces 13 101 11 [1,8,3,0,6,10,0,4,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209160
  decide +kernel

theorem step376123 : Forces 13 101 14 [1,8,3,0,6,0,10,4,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step376124 : Forces 13 101 14 [1,8,3,13,6,0,10,4,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step438150 : Forces 13 101 16 [1,8,3,0,6,13,10,4,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step438151 : Forces 13 101 16 [1,8,3,15,6,13,10,4,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step438152 : Forces 13 101 16 [1,8,3,0,6,13,10,4,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step446428 : Forces 13 101 17 [1,8,3,0,6,13,10,4,0,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446429 : Forces 13 101 17 [1,8,3,16,6,13,10,4,0,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step446430 : Forces 13 101 17 [1,8,3,0,6,13,10,4,16,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438153 : Forces 13 101 16 [1,8,3,0,6,13,10,4,0,15,5,2] [] Required := by
  refine splitGap ?_ step446428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417484 : Forces 13 101 15 [1,8,3,0,6,13,10,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step438150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438152⟩, step438153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376125 : Forces 13 101 14 [1,8,3,0,6,13,10,4,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step417484
  decide +kernel

theorem step376126 : Forces 13 101 14 [1,8,3,0,6,0,10,4,13,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step376127 : Forces 13 101 14 [1,8,3,0,6,0,10,4,0,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x992940d18c5122106)] ?_
  decide +kernel

theorem step301470 : Forces 13 101 13 [1,8,3,0,6,0,10,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step376123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376124⟩, True.intro⟩, step376125⟩, True.intro⟩, True.intro⟩, step376126⟩, step376127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209161 : Forces 13 101 12 [1,8,3,0,6,0,10,4,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301470
  decide +kernel

theorem step132777 : Forces 13 101 11 [1,8,3,0,6,0,10,4,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209161
  decide +kernel

theorem step132778 : Forces 13 101 11 [1,8,3,0,6,0,0,4,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step132779 : Forces 13 101 11 [1,8,3,0,6,0,0,4,0,10,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98941344831468a41852082902),(2,p 0x1294913463142108)] ?_
  decide +kernel

theorem step73316 : Forces 13 101 10 [1,8,3,0,6,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step132774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132775⟩, True.intro⟩, step132776⟩, step132777⟩, True.intro⟩, step132778⟩, step132779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34258 : Forces 13 101 9 [1,8,3,0,6,0,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73316
  decide +kernel

theorem step34259 : Forces 13 101 9 [1,0,3,8,6,0,0,4,0,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step73317 : Forces 13 101 10 [1,0,3,0,6,8,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step209162 : Forces 13 101 12 [1,9,3,0,6,8,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step209163 : Forces 13 101 12 [1,9,3,11,6,8,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step209164 : Forces 13 101 12 [1,9,3,0,6,8,11,4,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step209165 : Forces 13 101 12 [1,9,3,0,6,8,0,4,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step209166 : Forces 13 101 12 [1,9,3,0,6,8,0,4,0,11,5,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step132780 : Forces 13 101 11 [1,9,3,0,6,8,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step209162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209163⟩, True.intro⟩, True.intro⟩, step209164⟩, True.intro⟩, step209165⟩, step209166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73318 : Forces 13 101 10 [1,9,3,0,6,8,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132780
  decide +kernel

theorem step73319 : Forces 13 101 10 [1,0,3,9,6,8,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step73320 : Forces 13 101 10 [1,0,3,0,6,8,9,4,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73321 : Forces 13 101 10 [1,0,3,0,6,8,0,4,9,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73322 : Forces 13 101 10 [1,0,3,0,6,8,0,4,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step34260 : Forces 13 101 9 [1,0,3,0,6,8,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step73317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73318⟩, True.intro⟩, step73319⟩, True.intro⟩, True.intro⟩, step73320⟩, True.intro⟩, step73321⟩, step73322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73323 : Forces 13 101 10 [1,0,3,0,6,0,8,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73324 : Forces 13 101 10 [1,9,3,0,6,0,8,4,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73325 : Forces 13 101 10 [1,0,3,9,6,0,8,4,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step73326 : Forces 13 101 10 [1,0,3,0,6,9,8,4,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73327 : Forces 13 101 10 [1,0,3,0,6,0,8,4,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step132781 : Forces 13 101 11 [1,0,3,0,6,0,8,4,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132782 : Forces 13 101 11 [1,10,3,0,6,0,8,4,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step132783 : Forces 13 101 11 [1,0,3,10,6,0,8,4,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step132784 : Forces 13 101 11 [1,0,3,0,6,10,8,4,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step132785 : Forces 13 101 11 [1,0,3,0,6,0,8,4,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73328 : Forces 13 101 10 [1,0,3,0,6,0,8,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step132781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132782⟩, True.intro⟩, step132783⟩, True.intro⟩, step132784⟩, True.intro⟩, True.intro⟩, step132785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34261 : Forces 13 101 9 [1,0,3,0,6,0,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step73323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73324⟩, True.intro⟩, step73325⟩, True.intro⟩, step73326⟩, True.intro⟩, True.intro⟩, step73327⟩, step73328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34262 : Forces 13 101 9 [1,0,3,0,6,0,0,4,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482a992628d1883162882),(1,p 0x32629231482a990628d1883162882),(1,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step73329 : Forces 13 101 10 [1,0,3,0,6,0,0,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73330 : Forces 13 101 10 [1,9,3,0,6,0,0,4,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73331 : Forces 13 101 10 [1,0,3,9,6,0,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step73332 : Forces 13 101 10 [1,0,3,0,6,9,0,4,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step73333 : Forces 13 101 10 [1,0,3,0,6,0,9,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step73334 : Forces 13 101 10 [1,0,3,0,6,0,0,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34263 : Forces 13 101 9 [1,0,3,0,6,0,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step73329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73330⟩, True.intro⟩, step73331⟩, True.intro⟩, step73332⟩, step73333⟩, True.intro⟩, step73334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15254 : Forces 13 101 8 [1,0,3,0,6,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step34257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34258⟩, True.intro⟩, step34259⟩, True.intro⟩, step34260⟩, step34261⟩, True.intro⟩, step34262⟩, step34263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7031 : Forces 13 101 7 [1,0,3,0,6,0,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15254
  decide +kernel

theorem step34264 : Forces 13 101 9 [1,0,3,0,0,6,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step132786 : Forces 13 101 11 [1,8,3,0,0,6,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step132787 : Forces 13 101 11 [1,8,3,10,0,6,0,4,0,0,5,2] [] Required := by
  refine priced 10000 [(392,p 0x1964c4a0a92731118a40c51862883142),(981,p 0x32a92941120e61a2948),(196,p 0xaa64a50447398314a),(1960,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step376128 : Forces 13 101 14 [1,8,3,0,10,6,0,4,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376129 : Forces 13 101 14 [1,8,3,13,10,6,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step376130 : Forces 13 101 14 [1,8,3,0,10,6,13,4,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6532528122106),(1,p 0x5532528122106)] ?_
  decide +kernel

theorem step417485 : Forces 13 101 15 [1,8,3,0,10,6,0,4,13,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417486 : Forces 13 101 15 [1,8,3,14,10,6,0,4,13,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step417487 : Forces 13 101 15 [1,8,3,0,10,6,14,4,13,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x314a122106),(1,p 0x294a122106)] ?_
  decide +kernel

theorem step438154 : Forces 13 101 16 [1,8,3,0,10,6,0,4,13,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438155 : Forces 13 101 16 [1,8,3,15,10,6,0,4,13,14,5,2] [] Required := by
  refine collision 2 6 8 12 34 ?_
  decide +kernel

theorem step438156 : Forces 13 101 16 [1,8,3,0,10,6,15,4,13,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417488 : Forces 13 101 15 [1,8,3,0,10,6,0,4,13,14,5,2] [] Required := by
  refine splitGap ?_ step438154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438155⟩, True.intro⟩, True.intro⟩, step438156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376131 : Forces 13 101 14 [1,8,3,0,10,6,0,4,13,0,5,2] [] Required := by
  refine splitGap ?_ step417485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417486⟩, True.intro⟩, True.intro⟩, step417487⟩, True.intro⟩, True.intro⟩, step417488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376132 : Forces 13 101 14 [1,8,3,0,10,6,0,4,0,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x99294111ce6122106),(1,p 0x264a501ce7122106)] ?_
  decide +kernel

theorem step301471 : Forces 13 101 13 [1,8,3,0,10,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step376128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376129⟩, True.intro⟩, True.intro⟩, step376130⟩, True.intro⟩, step376131⟩, step376132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209167 : Forces 13 101 12 [1,8,3,0,10,6,0,4,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301471
  decide +kernel

theorem step132788 : Forces 13 101 11 [1,8,3,0,10,6,0,4,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209167
  decide +kernel

theorem step132789 : Forces 13 101 11 [1,8,3,0,0,6,10,4,0,0,5,2] [] Required := by
  refine priced 10001 [(1176,p 0x65525281a58841842082102),(589,p 0x65525281a48841842082102),(1764,p 0x55325281a2108),(589,p 0x5494a4314a),(588,p 0x5494a4294a)] ?_
  decide +kernel

theorem step376133 : Forces 13 101 14 [1,8,3,0,0,6,0,4,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step376134 : Forces 13 101 14 [1,8,3,13,0,6,0,4,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step438157 : Forces 13 101 16 [1,8,3,0,13,6,0,4,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446431 : Forces 13 101 17 [1,8,3,15,13,6,0,4,10,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446432 : Forces 13 101 17 [1,8,3,15,13,6,16,4,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step446433 : Forces 13 101 17 [1,8,3,15,13,6,0,4,10,16,5,2] [] Required := by
  refine collision 2 5 8 11 31 ?_
  decide +kernel

theorem step438158 : Forces 13 101 16 [1,8,3,15,13,6,0,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step446431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446432⟩, True.intro⟩, True.intro⟩, step446433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438159 : Forces 13 101 16 [1,8,3,0,13,6,15,4,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step446434 : Forces 13 101 17 [1,8,3,0,13,6,0,4,10,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446435 : Forces 13 101 17 [1,8,3,16,13,6,0,4,10,15,5,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step446436 : Forces 13 101 17 [1,8,3,0,13,6,16,4,10,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step438160 : Forces 13 101 16 [1,8,3,0,13,6,0,4,10,15,5,2] [] Required := by
  refine splitGap ?_ step446434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446435⟩, True.intro⟩, True.intro⟩, step446436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417489 : Forces 13 101 15 [1,8,3,0,13,6,0,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step438157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438158⟩, True.intro⟩, True.intro⟩, step438159⟩, True.intro⟩, True.intro⟩, step438160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376135 : Forces 13 101 14 [1,8,3,0,13,6,0,4,10,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417489
  decide +kernel

theorem step376136 : Forces 13 101 14 [1,8,3,0,0,6,13,4,10,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0xa5286922106)] ?_
  decide +kernel

theorem step376137 : Forces 13 101 14 [1,8,3,0,0,6,0,4,10,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step301472 : Forces 13 101 13 [1,8,3,0,0,6,0,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step376133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376134⟩, step376135⟩, True.intro⟩, step376136⟩, True.intro⟩, True.intro⟩, step376137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209168 : Forces 13 101 12 [1,8,3,0,0,6,0,4,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301472
  decide +kernel

theorem step132790 : Forces 13 101 11 [1,8,3,0,0,6,0,4,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209168
  decide +kernel

theorem step132791 : Forces 13 101 11 [1,8,3,0,0,6,0,4,0,10,5,2] [] Required := by
  refine priced 11 [(1,p 0xa9294111ce61a58841842082102),(2,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step73335 : Forces 13 101 10 [1,8,3,0,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step132786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132787⟩, step132788⟩, True.intro⟩, step132789⟩, True.intro⟩, step132790⟩, step132791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34265 : Forces 13 101 9 [1,8,3,0,0,6,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73335
  decide +kernel

theorem step73336 : Forces 13 101 10 [1,0,3,8,0,6,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step73337 : Forces 13 101 10 [1,9,3,8,0,6,0,4,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step73338 : Forces 13 101 10 [1,0,3,8,9,6,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step73339 : Forces 13 101 10 [1,0,3,8,0,6,9,4,0,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0624e312626414820a31a3082),(312,p 0x1964a4a04a4e25261e314818a3122082),(312,p 0x32a92940d14a4122082),(313,p 0x32992940d14a4122082),(313,p 0xca64a5018a50e1882)] ?_
  decide +kernel

theorem step73340 : Forces 13 101 10 [1,0,3,8,0,6,0,4,9,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step73341 : Forces 13 101 10 [1,0,3,8,0,6,0,4,0,9,5,2] [] Required := by
  refine priced 10004 [(114,p 0xc98941928e622414820a31a3082),(568,p 0xc98941324e622314818a3122082),(909,p 0xa92941120e61a294814a3122082)] ?_
  decide +kernel

theorem step34266 : Forces 13 101 9 [1,0,3,8,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step73336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73337⟩, True.intro⟩, True.intro⟩, step73338⟩, True.intro⟩, step73339⟩, True.intro⟩, step73340⟩, step73341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73342 : Forces 13 101 10 [1,0,3,0,8,6,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step209169 : Forces 13 101 12 [1,9,3,0,8,6,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step209170 : Forces 13 101 12 [1,9,3,11,8,6,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step209171 : Forces 13 101 12 [1,9,3,0,8,6,11,4,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step209172 : Forces 13 101 12 [1,9,3,0,8,6,0,4,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step209173 : Forces 13 101 12 [1,9,3,0,8,6,0,4,0,11,5,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step132792 : Forces 13 101 11 [1,9,3,0,8,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step209169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209170⟩, True.intro⟩, True.intro⟩, step209171⟩, True.intro⟩, step209172⟩, step209173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73343 : Forces 13 101 10 [1,9,3,0,8,6,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132792
  decide +kernel

theorem step73344 : Forces 13 101 10 [1,0,3,9,8,6,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step73345 : Forces 13 101 10 [1,0,3,0,8,6,9,4,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73346 : Forces 13 101 10 [1,0,3,0,8,6,0,4,9,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73347 : Forces 13 101 10 [1,0,3,0,8,6,0,4,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step34267 : Forces 13 101 9 [1,0,3,0,8,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step73342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73343⟩, True.intro⟩, step73344⟩, True.intro⟩, True.intro⟩, step73345⟩, True.intro⟩, step73346⟩, step73347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34268 : Forces 13 101 9 [1,0,3,0,0,6,8,4,0,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step73348 : Forces 13 101 10 [1,0,3,0,0,6,0,4,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step73349 : Forces 13 101 10 [1,9,3,0,0,6,0,4,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step73350 : Forces 13 101 10 [1,0,3,9,0,6,0,4,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step73351 : Forces 13 101 10 [1,0,3,0,9,6,0,4,8,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73352 : Forces 13 101 10 [1,0,3,0,0,6,9,4,8,0,5,2] [] Required := by
  refine priced 10003 [(1047,p 0x64c5245a9044d1883122082),(232,p 0x3252923c910830e1882),(233,p 0x529434910830e1882),(232,p 0x52942c910830e1882),(233,p 0x14a50b10840e1882)] ?_
  decide +kernel

theorem step73353 : Forces 13 101 10 [1,0,3,0,0,6,0,4,8,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step34269 : Forces 13 101 9 [1,0,3,0,0,6,0,4,8,0,5,2] [] Required := by
  refine splitGap ?_ step73348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73349⟩, True.intro⟩, step73350⟩, step73351⟩, True.intro⟩, step73352⟩, True.intro⟩, True.intro⟩, step73353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73354 : Forces 13 101 10 [1,0,3,0,0,6,0,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73355 : Forces 13 101 10 [1,9,3,0,0,6,0,4,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step132793 : Forces 13 101 11 [1,0,3,9,0,6,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step132794 : Forces 13 101 11 [1,10,3,9,0,6,0,4,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132795 : Forces 13 101 11 [1,0,3,9,10,6,0,4,0,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step132796 : Forces 13 101 11 [1,0,3,9,0,6,10,4,0,8,5,2] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e312622414820a31a3082),(681,p 0x992940d14a40e1882),(682,p 0x264a5014a50e1882)] ?_
  decide +kernel

theorem step132797 : Forces 13 101 11 [1,0,3,9,0,6,0,4,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step73356 : Forces 13 101 10 [1,0,3,9,0,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step132793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132794⟩, True.intro⟩, True.intro⟩, step132795⟩, True.intro⟩, step132796⟩, True.intro⟩, step132797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73357 : Forces 13 101 10 [1,0,3,0,9,6,0,4,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step73358 : Forces 13 101 10 [1,0,3,0,0,6,9,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step73359 : Forces 13 101 10 [1,0,3,0,0,6,0,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34270 : Forces 13 101 9 [1,0,3,0,0,6,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step73354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73355⟩, True.intro⟩, step73356⟩, step73357⟩, True.intro⟩, step73358⟩, True.intro⟩, step73359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15255 : Forces 13 101 8 [1,0,3,0,0,6,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step34264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34265⟩, True.intro⟩, step34266⟩, step34267⟩, True.intro⟩, step34268⟩, True.intro⟩, step34269⟩, step34270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7032 : Forces 13 101 7 [1,0,3,0,0,6,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15255
  decide +kernel

theorem step34271 : Forces 13 101 9 [1,0,3,0,0,0,6,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step34272 : Forces 13 101 9 [1,8,3,0,0,0,6,4,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32a92940949c89e58a41842082102),(1,p 0x65325281e5922106),(1,p 0x1725291e5922106),(1,p 0x1525291a294a),(2,p 0x94a4294a)] ?_
  decide +kernel

theorem step34273 : Forces 13 101 9 [1,0,3,8,0,0,6,4,0,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x32c98940c49caa2414820a3162882),(577,p 0x32a92940949c89e294814a3122082),(576,p 0x32a92940949c896294814a3122082)] ?_
  decide +kernel

theorem step73360 : Forces 13 101 10 [1,0,3,0,8,0,6,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73361 : Forces 13 101 10 [1,9,3,0,8,0,6,4,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step73362 : Forces 13 101 10 [1,0,3,9,8,0,6,4,0,0,5,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step73363 : Forces 13 101 10 [1,0,3,0,8,9,6,4,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73364 : Forces 13 101 10 [1,0,3,0,8,0,6,4,9,0,5,2] [] Required := by
  refine priced 10000 [(55,p 0x19314918a40c51ca9262932483224082),(769,p 0x19314918a40c51c992628f1883162882),(55,p 0xa52888e628b1483122082),(1374,p 0xa1082)] ?_
  decide +kernel

theorem step209174 : Forces 13 101 12 [1,0,3,0,8,0,6,4,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209175 : Forces 13 101 12 [1,11,3,0,8,0,6,4,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step209176 : Forces 13 101 12 [1,0,3,11,8,0,6,4,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step209177 : Forces 13 101 12 [1,0,3,0,8,11,6,4,0,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938b14830e1882)] ?_
  decide +kernel

theorem step209178 : Forces 13 101 12 [1,0,3,0,8,0,6,4,11,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step132798 : Forces 13 101 11 [1,0,3,0,8,0,6,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step209174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209175⟩, True.intro⟩, step209176⟩, True.intro⟩, step209177⟩, True.intro⟩, True.intro⟩, step209178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73365 : Forces 13 101 10 [1,0,3,0,8,0,6,4,0,9,5,2] [] Required := by
  refine advance 6 8 ?_ step132798
  decide +kernel

theorem step34274 : Forces 13 101 9 [1,0,3,0,8,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step73360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73361⟩, True.intro⟩, step73362⟩, True.intro⟩, step73363⟩, True.intro⟩, True.intro⟩, step73364⟩, step73365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34275 : Forces 13 101 9 [1,0,3,0,0,8,6,4,0,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step34276 : Forces 13 101 9 [1,0,3,0,0,0,6,4,8,0,5,2] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step73366 : Forces 13 101 10 [1,0,3,0,0,0,6,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step73367 : Forces 13 101 10 [1,9,3,0,0,0,6,4,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73368 : Forces 13 101 10 [1,0,3,9,0,0,6,4,0,8,5,2] [] Required := by
  refine priced 10003 [(435,p 0xc98940c49caa241481ca3162882),(163,p 0xc94940949c89a294814a3122082),(924,p 0x5494a089a294814a3122082)] ?_
  decide +kernel

theorem step209179 : Forces 13 101 12 [1,0,3,0,9,0,6,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209180 : Forces 13 101 12 [1,11,3,0,9,0,6,4,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step209181 : Forces 13 101 12 [1,0,3,11,9,0,6,4,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e4c8314418820c3162882),(1,p 0x992940f18c50e1882),(1,p 0x25290e1882)] ?_
  decide +kernel

theorem step209182 : Forces 13 101 12 [1,0,3,0,9,11,6,4,0,8,5,2] [] Required := by
  refine priced 2001 [(91,p 0x64c4a0624e29261292912083162882),(318,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step209183 : Forces 13 101 12 [1,0,3,0,9,0,6,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step132799 : Forces 13 101 11 [1,0,3,0,9,0,6,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step209179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209180⟩, True.intro⟩, step209181⟩, True.intro⟩, step209182⟩, True.intro⟩, True.intro⟩, step209183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73369 : Forces 13 101 10 [1,0,3,0,9,0,6,4,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step132799
  decide +kernel

theorem step73370 : Forces 13 101 10 [1,0,3,0,0,9,6,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step73371 : Forces 13 101 10 [1,0,3,0,0,0,6,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34277 : Forces 13 101 9 [1,0,3,0,0,0,6,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step73366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73367⟩, True.intro⟩, step73368⟩, step73369⟩, step73370⟩, True.intro⟩, True.intro⟩, step73371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15256 : Forces 13 101 8 [1,0,3,0,0,0,6,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step34271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34272⟩, True.intro⟩, step34273⟩, step34274⟩, step34275⟩, True.intro⟩, True.intro⟩, step34276⟩, step34277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7033 : Forces 13 101 7 [1,0,3,0,0,0,6,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15256
  decide +kernel

theorem step7034 : Forces 13 101 7 [1,0,3,0,0,0,0,4,6,0,5,2] [] Required := by
  refine priced 10000 [(748,p 0x64c524629055344d1883162882),(233,p 0x64c52462904d344d1883122082),(47,p 0x64c52462904d344b1483122082),(187,p 0x44f2c910830e1882),(187,p 0x3cd14a50e1882),(280,p 0xf18c60e1082)] ?_
  decide +kernel

end Pure13L101
