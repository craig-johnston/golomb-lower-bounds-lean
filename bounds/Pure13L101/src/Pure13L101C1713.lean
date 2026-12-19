import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43319 : Forces 13 101 9 [1,0,6,0,0,7,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step153102 : Forces 13 101 11 [1,8,6,0,0,7,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step234331 : Forces 13 101 12 [1,8,6,10,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234332 : Forces 13 101 12 [1,8,6,10,11,7,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step329609 : Forces 13 101 13 [1,8,6,10,0,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329610 : Forces 13 101 13 [1,8,6,10,12,7,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step329611 : Forces 13 101 13 [1,8,6,10,0,7,11,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329612 : Forces 13 101 13 [1,8,6,10,0,7,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step234333 : Forces 13 101 12 [1,8,6,10,0,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329610⟩, True.intro⟩, True.intro⟩, step329611⟩, True.intro⟩, step329612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234334 : Forces 13 101 12 [1,8,6,10,0,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234335 : Forces 13 101 12 [1,8,6,10,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153103 : Forces 13 101 11 [1,8,6,10,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234332⟩, True.intro⟩, step234333⟩, step234334⟩, True.intro⟩, step234335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234336 : Forces 13 101 12 [1,8,6,0,10,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234337 : Forces 13 101 12 [1,8,6,11,10,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step329613 : Forces 13 101 13 [1,8,6,0,10,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329614 : Forces 13 101 13 [1,8,6,12,10,7,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step394911 : Forces 13 101 14 [1,8,6,0,10,7,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394912 : Forces 13 101 14 [1,8,6,13,10,7,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394913 : Forces 13 101 14 [1,8,6,0,10,7,11,12,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329615 : Forces 13 101 13 [1,8,6,0,10,7,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329616 : Forces 13 101 13 [1,8,6,0,10,7,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234338 : Forces 13 101 12 [1,8,6,0,10,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329615⟩, True.intro⟩, step329616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234339 : Forces 13 101 12 [1,8,6,0,10,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234340 : Forces 13 101 12 [1,8,6,0,10,7,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step153104 : Forces 13 101 11 [1,8,6,0,10,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234337⟩, True.intro⟩, True.intro⟩, step234338⟩, step234339⟩, True.intro⟩, step234340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234341 : Forces 13 101 12 [1,8,6,0,0,7,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step234342 : Forces 13 101 12 [1,8,6,11,0,7,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step329617 : Forces 13 101 13 [1,8,6,0,11,7,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329618 : Forces 13 101 13 [1,8,6,12,11,7,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step394914 : Forces 13 101 14 [1,8,6,0,11,7,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394915 : Forces 13 101 14 [1,8,6,13,11,7,10,12,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step394916 : Forces 13 101 14 [1,8,6,0,11,7,10,12,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329619 : Forces 13 101 13 [1,8,6,0,11,7,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329620 : Forces 13 101 13 [1,8,6,0,11,7,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234343 : Forces 13 101 12 [1,8,6,0,11,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329619⟩, True.intro⟩, step329620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234344 : Forces 13 101 12 [1,8,6,0,0,7,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234345 : Forces 13 101 12 [1,8,6,0,0,7,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step153105 : Forces 13 101 11 [1,8,6,0,0,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234342⟩, step234343⟩, True.intro⟩, True.intro⟩, step234344⟩, True.intro⟩, step234345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153106 : Forces 13 101 11 [1,8,6,0,0,7,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step153107 : Forces 13 101 11 [1,8,6,0,0,7,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step90040 : Forces 13 101 10 [1,8,6,0,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153103⟩, step153104⟩, True.intro⟩, step153105⟩, step153106⟩, True.intro⟩, step153107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43320 : Forces 13 101 9 [1,8,6,0,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90040
  decide +kernel

theorem step90041 : Forces 13 101 10 [1,0,6,8,0,7,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step234346 : Forces 13 101 12 [1,9,6,8,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234347 : Forces 13 101 12 [1,9,6,8,11,7,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step329621 : Forces 13 101 13 [1,9,6,8,0,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329622 : Forces 13 101 13 [1,9,6,8,12,7,11,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step329623 : Forces 13 101 13 [1,9,6,8,0,7,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329624 : Forces 13 101 13 [1,9,6,8,0,7,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234348 : Forces 13 101 12 [1,9,6,8,0,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329622⟩, True.intro⟩, True.intro⟩, step329623⟩, True.intro⟩, step329624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234349 : Forces 13 101 12 [1,9,6,8,0,7,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234350 : Forces 13 101 12 [1,9,6,8,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153108 : Forces 13 101 11 [1,9,6,8,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234347⟩, True.intro⟩, step234348⟩, step234349⟩, True.intro⟩, step234350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90042 : Forces 13 101 10 [1,9,6,8,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153108
  decide +kernel

theorem step90043 : Forces 13 101 10 [1,0,6,8,9,7,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step90044 : Forces 13 101 10 [1,0,6,8,0,7,9,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153109 : Forces 13 101 11 [1,0,6,8,0,7,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step329625 : Forces 13 101 13 [1,10,6,8,0,7,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329626 : Forces 13 101 13 [1,10,6,8,12,7,0,9,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step329627 : Forces 13 101 13 [1,10,6,8,0,7,12,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329628 : Forces 13 101 13 [1,10,6,8,0,7,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234351 : Forces 13 101 12 [1,10,6,8,0,7,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329626⟩, True.intro⟩, step329627⟩, True.intro⟩, True.intro⟩, step329628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153110 : Forces 13 101 11 [1,10,6,8,0,7,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234351
  decide +kernel

theorem step153111 : Forces 13 101 11 [1,0,6,8,10,7,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153112 : Forces 13 101 11 [1,0,6,8,0,7,10,9,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e314818a3122082)] ?_
  decide +kernel

theorem step153113 : Forces 13 101 11 [1,0,6,8,0,7,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90045 : Forces 13 101 10 [1,0,6,8,0,7,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153110⟩, True.intro⟩, True.intro⟩, step153111⟩, True.intro⟩, step153112⟩, True.intro⟩, True.intro⟩, step153113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90046 : Forces 13 101 10 [1,0,6,8,0,7,0,0,4,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43321 : Forces 13 101 9 [1,0,6,8,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90042⟩, True.intro⟩, True.intro⟩, step90043⟩, True.intro⟩, step90044⟩, step90045⟩, True.intro⟩, step90046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90047 : Forces 13 101 10 [1,0,6,0,8,7,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step90048 : Forces 13 101 10 [1,9,6,0,8,7,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step90049 : Forces 13 101 10 [1,0,6,9,8,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step153114 : Forces 13 101 11 [1,0,6,0,8,7,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153115 : Forces 13 101 11 [1,10,6,0,8,7,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153116 : Forces 13 101 11 [1,0,6,10,8,7,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step234352 : Forces 13 101 12 [1,0,6,0,8,7,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step394917 : Forces 13 101 14 [1,11,6,0,8,7,9,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394918 : Forces 13 101 14 [1,11,6,13,8,7,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step394919 : Forces 13 101 14 [1,11,6,0,8,7,9,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329629 : Forces 13 101 13 [1,11,6,0,8,7,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234353 : Forces 13 101 12 [1,11,6,0,8,7,9,10,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step329629
  decide +kernel

theorem step234354 : Forces 13 101 12 [1,0,6,11,8,7,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step234355 : Forces 13 101 12 [1,0,6,0,8,7,9,10,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153117 : Forces 13 101 11 [1,0,6,0,8,7,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step234353⟩, True.intro⟩, step234354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153118 : Forces 13 101 11 [1,0,6,0,8,7,9,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90050 : Forces 13 101 10 [1,0,6,0,8,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153115⟩, True.intro⟩, step153116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153117⟩, True.intro⟩, step153118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153119 : Forces 13 101 11 [1,0,6,0,8,7,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step329630 : Forces 13 101 13 [1,10,6,0,8,7,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step329631 : Forces 13 101 13 [1,10,6,12,8,7,0,9,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step428597 : Forces 13 101 15 [1,10,6,0,8,7,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428598 : Forces 13 101 15 [1,10,6,14,8,7,12,9,4,0,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step428599 : Forces 13 101 15 [1,10,6,0,8,7,12,9,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394920 : Forces 13 101 14 [1,10,6,0,8,7,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329632 : Forces 13 101 13 [1,10,6,0,8,7,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394920
  decide +kernel

theorem step329633 : Forces 13 101 13 [1,10,6,0,8,7,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234356 : Forces 13 101 12 [1,10,6,0,8,7,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329631⟩, True.intro⟩, True.intro⟩, step329632⟩, True.intro⟩, True.intro⟩, step329633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153120 : Forces 13 101 11 [1,10,6,0,8,7,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234356
  decide +kernel

theorem step153121 : Forces 13 101 11 [1,0,6,10,8,7,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153122 : Forces 13 101 11 [1,0,6,0,8,7,10,9,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153123 : Forces 13 101 11 [1,0,6,0,8,7,0,9,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90051 : Forces 13 101 10 [1,0,6,0,8,7,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153120⟩, True.intro⟩, step153121⟩, True.intro⟩, True.intro⟩, step153122⟩, True.intro⟩, True.intro⟩, step153123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90052 : Forces 13 101 10 [1,0,6,0,8,7,0,0,4,9,3,2] [] Required := by
  refine priced 10000 [(208,p 0x65930e614728f1c83162882),(973,p 0x4d11ce60e728d14830e1882),(138,p 0x4cf1ce60e728d14830e1882),(973,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step43322 : Forces 13 101 9 [1,0,6,0,8,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90048⟩, True.intro⟩, step90049⟩, True.intro⟩, True.intro⟩, step90050⟩, step90051⟩, True.intro⟩, step90052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90053 : Forces 13 101 10 [1,0,6,0,0,7,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step90054 : Forces 13 101 10 [1,9,6,0,0,7,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90055 : Forces 13 101 10 [1,0,6,9,0,7,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step153124 : Forces 13 101 11 [1,0,6,0,9,7,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153125 : Forces 13 101 11 [1,10,6,0,9,7,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153126 : Forces 13 101 11 [1,0,6,10,9,7,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step234357 : Forces 13 101 12 [1,0,6,0,9,7,8,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step234358 : Forces 13 101 12 [1,11,6,0,9,7,8,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step234359 : Forces 13 101 12 [1,0,6,11,9,7,8,10,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step234360 : Forces 13 101 12 [1,0,6,0,9,7,8,10,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153127 : Forces 13 101 11 [1,0,6,0,9,7,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step234358⟩, True.intro⟩, step234359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153128 : Forces 13 101 11 [1,0,6,0,9,7,8,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90056 : Forces 13 101 10 [1,0,6,0,9,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153125⟩, True.intro⟩, step153126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153127⟩, True.intro⟩, step153128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153129 : Forces 13 101 11 [1,0,6,0,0,7,8,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153130 : Forces 13 101 11 [1,10,6,0,0,7,8,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step153131 : Forces 13 101 11 [1,0,6,10,0,7,8,9,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step153132 : Forces 13 101 11 [1,0,6,0,10,7,8,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153133 : Forces 13 101 11 [1,0,6,0,0,7,8,9,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90057 : Forces 13 101 10 [1,0,6,0,0,7,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153130⟩, True.intro⟩, step153131⟩, step153132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90058 : Forces 13 101 10 [1,0,6,0,0,7,8,0,4,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step43323 : Forces 13 101 9 [1,0,6,0,0,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90054⟩, True.intro⟩, step90055⟩, step90056⟩, True.intro⟩, True.intro⟩, step90057⟩, True.intro⟩, step90058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90059 : Forces 13 101 10 [1,0,6,0,0,7,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step234361 : Forces 13 101 12 [1,9,6,0,0,7,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394921 : Forces 13 101 14 [1,9,6,11,0,7,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428600 : Forces 13 101 15 [1,9,6,11,13,7,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428601 : Forces 13 101 15 [1,9,6,11,13,7,14,8,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step428602 : Forces 13 101 15 [1,9,6,11,13,7,0,8,4,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step394922 : Forces 13 101 14 [1,9,6,11,13,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428601⟩, True.intro⟩, True.intro⟩, step428602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428603 : Forces 13 101 15 [1,9,6,11,0,7,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428604 : Forces 13 101 15 [1,9,6,11,14,7,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428605 : Forces 13 101 15 [1,9,6,11,0,7,13,8,4,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step394923 : Forces 13 101 14 [1,9,6,11,0,7,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394924 : Forces 13 101 14 [1,9,6,11,0,7,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329634 : Forces 13 101 13 [1,9,6,11,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394922⟩, True.intro⟩, step394923⟩, True.intro⟩, True.intro⟩, step394924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234362 : Forces 13 101 12 [1,9,6,11,0,7,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329634
  decide +kernel

theorem step394925 : Forces 13 101 14 [1,9,6,0,11,7,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428606 : Forces 13 101 15 [1,9,6,13,11,7,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428607 : Forces 13 101 15 [1,9,6,13,11,7,14,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step428608 : Forces 13 101 15 [1,9,6,13,11,7,0,8,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394926 : Forces 13 101 14 [1,9,6,13,11,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428607⟩, True.intro⟩, True.intro⟩, step428608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428609 : Forces 13 101 15 [1,9,6,0,11,7,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428610 : Forces 13 101 15 [1,9,6,14,11,7,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428611 : Forces 13 101 15 [1,9,6,0,11,7,13,8,4,14,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step394927 : Forces 13 101 14 [1,9,6,0,11,7,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394928 : Forces 13 101 14 [1,9,6,0,11,7,0,8,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329635 : Forces 13 101 13 [1,9,6,0,11,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394926⟩, True.intro⟩, True.intro⟩, step394927⟩, True.intro⟩, True.intro⟩, step394928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234363 : Forces 13 101 12 [1,9,6,0,11,7,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329635
  decide +kernel

theorem step394929 : Forces 13 101 14 [1,9,6,0,0,7,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step394930 : Forces 13 101 14 [1,9,6,13,0,7,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step428612 : Forces 13 101 15 [1,9,6,0,13,7,11,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428613 : Forces 13 101 15 [1,9,6,14,13,7,11,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step428614 : Forces 13 101 15 [1,9,6,0,13,7,11,8,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394931 : Forces 13 101 14 [1,9,6,0,13,7,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394932 : Forces 13 101 14 [1,9,6,0,0,7,11,8,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329636 : Forces 13 101 13 [1,9,6,0,0,7,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394930⟩, step394931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234364 : Forces 13 101 12 [1,9,6,0,0,7,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329636
  decide +kernel

theorem step234365 : Forces 13 101 12 [1,9,6,0,0,7,0,8,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153134 : Forces 13 101 11 [1,9,6,0,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234362⟩, step234363⟩, True.intro⟩, step234364⟩, True.intro⟩, True.intro⟩, step234365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90060 : Forces 13 101 10 [1,9,6,0,0,7,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153134
  decide +kernel

theorem step153135 : Forces 13 101 11 [1,0,6,9,0,7,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step394933 : Forces 13 101 14 [1,10,6,9,0,7,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394934 : Forces 13 101 14 [1,10,6,9,13,7,0,8,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step394935 : Forces 13 101 14 [1,10,6,9,0,7,13,8,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step394936 : Forces 13 101 14 [1,10,6,9,0,7,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329637 : Forces 13 101 13 [1,10,6,9,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394934⟩, True.intro⟩, step394935⟩, True.intro⟩, True.intro⟩, step394936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234366 : Forces 13 101 12 [1,10,6,9,0,7,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329637
  decide +kernel

theorem step153136 : Forces 13 101 11 [1,10,6,9,0,7,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234366
  decide +kernel

theorem step153137 : Forces 13 101 11 [1,0,6,9,10,7,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153138 : Forces 13 101 11 [1,0,6,9,0,7,10,8,4,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x326292314822394818a3162882),(869,p 0x32629229481e314814a3122082),(653,p 0xa1082)] ?_
  decide +kernel

theorem step153139 : Forces 13 101 11 [1,0,6,9,0,7,0,8,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90061 : Forces 13 101 10 [1,0,6,9,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153136⟩, True.intro⟩, True.intro⟩, step153137⟩, True.intro⟩, step153138⟩, True.intro⟩, True.intro⟩, step153139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153140 : Forces 13 101 11 [1,0,6,0,9,7,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step153141 : Forces 13 101 11 [1,10,6,0,9,7,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153142 : Forces 13 101 11 [1,0,6,10,9,7,0,8,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step153143 : Forces 13 101 11 [1,0,6,0,9,7,10,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153144 : Forces 13 101 11 [1,0,6,0,9,7,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step90062 : Forces 13 101 10 [1,0,6,0,9,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153141⟩, True.intro⟩, step153142⟩, True.intro⟩, True.intro⟩, step153143⟩, True.intro⟩, True.intro⟩, step153144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153145 : Forces 13 101 11 [1,0,6,0,0,7,9,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153146 : Forces 13 101 11 [1,10,6,0,0,7,9,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step153147 : Forces 13 101 11 [1,0,6,10,0,7,9,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153148 : Forces 13 101 11 [1,0,6,0,10,7,9,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153149 : Forces 13 101 11 [1,0,6,0,0,7,9,8,4,10,3,2] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step90063 : Forces 13 101 10 [1,0,6,0,0,7,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153146⟩, True.intro⟩, step153147⟩, step153148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90064 : Forces 13 101 10 [1,0,6,0,0,7,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43324 : Forces 13 101 9 [1,0,6,0,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90060⟩, True.intro⟩, step90061⟩, step90062⟩, True.intro⟩, step90063⟩, True.intro⟩, True.intro⟩, step90064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43325 : Forces 13 101 9 [1,0,6,0,0,7,0,0,4,8,3,2] [] Required := by
  refine priced 10001 [(345,p 0xcaa49cc44f1c83122082),(172,p 0xaa641cc3cd1483122082),(173,p 0xaa241cc3cd10830e1882),(1207,p 0xa9e39cc34b10830e1882),(344,p 0x99e39cc34b10830e1882)] ?_
  decide +kernel

theorem step19363 : Forces 13 101 8 [1,0,6,0,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43320⟩, True.intro⟩, step43321⟩, step43322⟩, True.intro⟩, step43323⟩, step43324⟩, True.intro⟩, step43325⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
