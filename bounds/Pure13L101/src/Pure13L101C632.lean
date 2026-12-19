import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30322 : Forces 13 101 9 [1,0,4,0,6,0,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step118397 : Forces 13 101 11 [1,8,4,0,6,0,0,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step118398 : Forces 13 101 11 [1,8,4,10,6,0,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step188645 : Forces 13 101 12 [1,8,4,0,6,10,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188646 : Forces 13 101 12 [1,8,4,11,6,10,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410221 : Forces 13 101 15 [1,8,4,0,6,10,11,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410222 : Forces 13 101 15 [1,8,4,14,6,10,11,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step410223 : Forces 13 101 15 [1,8,4,0,6,10,11,14,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step410224 : Forces 13 101 15 [1,8,4,0,6,10,11,0,7,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361556 : Forces 13 101 14 [1,8,4,0,6,10,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step410221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410223⟩, True.intro⟩, step410224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276251 : Forces 13 101 13 [1,8,4,0,6,10,11,0,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361556
  decide +kernel

theorem step188647 : Forces 13 101 12 [1,8,4,0,6,10,11,0,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276251
  decide +kernel

theorem step410225 : Forces 13 101 15 [1,8,4,0,6,10,0,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410226 : Forces 13 101 15 [1,8,4,14,6,10,0,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434883 : Forces 13 101 16 [1,8,4,0,6,10,14,11,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434884 : Forces 13 101 16 [1,8,4,15,6,10,14,11,7,0,2,3] [] Required := by
  refine collision 2 5 6 8 25 ?_
  decide +kernel

theorem step434885 : Forces 13 101 16 [1,8,4,0,6,10,14,11,7,15,2,3] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step410227 : Forces 13 101 15 [1,8,4,0,6,10,14,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step434883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410228 : Forces 13 101 15 [1,8,4,0,6,10,0,11,7,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361557 : Forces 13 101 14 [1,8,4,0,6,10,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step410225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410226⟩, True.intro⟩, True.intro⟩, step410227⟩, True.intro⟩, True.intro⟩, step410228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276252 : Forces 13 101 13 [1,8,4,0,6,10,0,11,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361557
  decide +kernel

theorem step188648 : Forces 13 101 12 [1,8,4,0,6,10,0,11,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276252
  decide +kernel

theorem step188649 : Forces 13 101 12 [1,8,4,0,6,10,0,0,7,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step118399 : Forces 13 101 11 [1,8,4,0,6,10,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188646⟩, True.intro⟩, True.intro⟩, step188647⟩, step188648⟩, True.intro⟩, step188649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188650 : Forces 13 101 12 [1,8,4,0,6,0,10,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188651 : Forces 13 101 12 [1,8,4,11,6,0,10,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step410229 : Forces 13 101 15 [1,8,4,0,6,11,10,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410230 : Forces 13 101 15 [1,8,4,14,6,11,10,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step410231 : Forces 13 101 15 [1,8,4,0,6,11,10,14,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step410232 : Forces 13 101 15 [1,8,4,0,6,11,10,0,7,14,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step361558 : Forces 13 101 14 [1,8,4,0,6,11,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step410229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410231⟩, True.intro⟩, step410232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276253 : Forces 13 101 13 [1,8,4,0,6,11,10,0,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361558
  decide +kernel

theorem step188652 : Forces 13 101 12 [1,8,4,0,6,11,10,0,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276253
  decide +kernel

theorem step410233 : Forces 13 101 15 [1,8,4,0,6,0,10,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410234 : Forces 13 101 15 [1,8,4,14,6,0,10,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434886 : Forces 13 101 16 [1,8,4,0,6,14,10,11,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434887 : Forces 13 101 16 [1,8,4,15,6,14,10,11,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434888 : Forces 13 101 16 [1,8,4,0,6,14,10,11,7,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410235 : Forces 13 101 15 [1,8,4,0,6,14,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step434886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410236 : Forces 13 101 15 [1,8,4,0,6,0,10,11,7,14,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step361559 : Forces 13 101 14 [1,8,4,0,6,0,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step410233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410234⟩, True.intro⟩, step410235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276254 : Forces 13 101 13 [1,8,4,0,6,0,10,11,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361559
  decide +kernel

theorem step188653 : Forces 13 101 12 [1,8,4,0,6,0,10,11,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276254
  decide +kernel

theorem step188654 : Forces 13 101 12 [1,8,4,0,6,0,10,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118400 : Forces 13 101 11 [1,8,4,0,6,0,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188651⟩, True.intro⟩, step188652⟩, True.intro⟩, step188653⟩, True.intro⟩, step188654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188655 : Forces 13 101 12 [1,8,4,0,6,0,0,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step188656 : Forces 13 101 12 [1,8,4,11,6,0,0,10,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step188657 : Forces 13 101 12 [1,8,4,0,6,11,0,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step410237 : Forces 13 101 15 [1,8,4,0,6,0,11,10,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410238 : Forces 13 101 15 [1,8,4,14,6,0,11,10,7,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904473143188)] ?_
  decide +kernel

theorem step434889 : Forces 13 101 16 [1,8,4,0,6,14,11,10,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434890 : Forces 13 101 16 [1,8,4,15,6,14,11,10,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434891 : Forces 13 101 16 [1,8,4,0,6,14,11,10,7,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410239 : Forces 13 101 15 [1,8,4,0,6,14,11,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step434889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410240 : Forces 13 101 15 [1,8,4,0,6,0,11,10,7,14,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step361560 : Forces 13 101 14 [1,8,4,0,6,0,11,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step410237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410238⟩, True.intro⟩, step410239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276255 : Forces 13 101 13 [1,8,4,0,6,0,11,10,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361560
  decide +kernel

theorem step188658 : Forces 13 101 12 [1,8,4,0,6,0,11,10,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276255
  decide +kernel

theorem step188659 : Forces 13 101 12 [1,8,4,0,6,0,0,10,7,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118401 : Forces 13 101 11 [1,8,4,0,6,0,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step188655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188656⟩, True.intro⟩, step188657⟩, step188658⟩, True.intro⟩, True.intro⟩, step188659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118402 : Forces 13 101 11 [1,8,4,0,6,0,0,0,7,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64202 : Forces 13 101 10 [1,8,4,0,6,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118398⟩, True.intro⟩, step118399⟩, step118400⟩, step118401⟩, True.intro⟩, step118402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30323 : Forces 13 101 9 [1,8,4,0,6,0,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64202
  decide +kernel

theorem step30324 : Forces 13 101 9 [1,0,4,8,6,0,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step64203 : Forces 13 101 10 [1,0,4,0,6,8,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step64204 : Forces 13 101 10 [1,9,4,0,6,8,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step64205 : Forces 13 101 10 [1,0,4,9,6,8,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118403 : Forces 13 101 11 [1,0,4,0,6,8,9,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118404 : Forces 13 101 11 [1,10,4,0,6,8,9,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118405 : Forces 13 101 11 [1,0,4,10,6,8,9,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step118406 : Forces 13 101 11 [1,0,4,0,6,8,9,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step118407 : Forces 13 101 11 [1,0,4,0,6,8,9,0,7,10,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step64206 : Forces 13 101 10 [1,0,4,0,6,8,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118404⟩, True.intro⟩, step118405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118406⟩, True.intro⟩, step118407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118408 : Forces 13 101 11 [1,0,4,0,6,8,0,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118409 : Forces 13 101 11 [1,10,4,0,6,8,0,9,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118410 : Forces 13 101 11 [1,0,4,10,6,8,0,9,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step188660 : Forces 13 101 12 [1,0,4,0,6,8,10,9,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188661 : Forces 13 101 12 [1,11,4,0,6,8,10,9,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step188662 : Forces 13 101 12 [1,0,4,11,6,8,10,9,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step188663 : Forces 13 101 12 [1,0,4,0,6,8,10,9,7,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118411 : Forces 13 101 11 [1,0,4,0,6,8,10,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step188660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188661⟩, True.intro⟩, step188662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118412 : Forces 13 101 11 [1,0,4,0,6,8,0,9,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64207 : Forces 13 101 10 [1,0,4,0,6,8,0,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step118408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118409⟩, True.intro⟩, step118410⟩, True.intro⟩, True.intro⟩, step118411⟩, True.intro⟩, True.intro⟩, step118412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64208 : Forces 13 101 10 [1,0,4,0,6,8,0,0,7,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step30325 : Forces 13 101 9 [1,0,4,0,6,8,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64204⟩, True.intro⟩, step64205⟩, True.intro⟩, True.intro⟩, step64206⟩, step64207⟩, True.intro⟩, step64208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64209 : Forces 13 101 10 [1,0,4,0,6,0,8,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188664 : Forces 13 101 12 [1,9,4,0,6,0,8,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188665 : Forces 13 101 12 [1,9,4,11,6,0,8,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276256 : Forces 13 101 13 [1,9,4,0,6,11,8,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276257 : Forces 13 101 13 [1,9,4,12,6,11,8,0,7,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step276258 : Forces 13 101 13 [1,9,4,0,6,11,8,12,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276259 : Forces 13 101 13 [1,9,4,0,6,11,8,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188666 : Forces 13 101 12 [1,9,4,0,6,11,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step276256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276258⟩, True.intro⟩, step276259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276260 : Forces 13 101 13 [1,9,4,0,6,0,8,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276261 : Forces 13 101 13 [1,9,4,12,6,0,8,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step276262 : Forces 13 101 13 [1,9,4,0,6,12,8,11,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step276263 : Forces 13 101 13 [1,9,4,0,6,0,8,11,7,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188667 : Forces 13 101 12 [1,9,4,0,6,0,8,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step276260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276261⟩, True.intro⟩, step276262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188668 : Forces 13 101 12 [1,9,4,0,6,0,8,0,7,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118413 : Forces 13 101 11 [1,9,4,0,6,0,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188665⟩, True.intro⟩, step188666⟩, True.intro⟩, step188667⟩, True.intro⟩, step188668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64210 : Forces 13 101 10 [1,9,4,0,6,0,8,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118413
  decide +kernel

theorem step64211 : Forces 13 101 10 [1,0,4,9,6,0,8,0,7,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step118414 : Forces 13 101 11 [1,0,4,0,6,9,8,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118415 : Forces 13 101 11 [1,10,4,0,6,9,8,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118416 : Forces 13 101 11 [1,0,4,10,6,9,8,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118417 : Forces 13 101 11 [1,0,4,0,6,9,8,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step118418 : Forces 13 101 11 [1,0,4,0,6,9,8,0,7,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64212 : Forces 13 101 10 [1,0,4,0,6,9,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118415⟩, True.intro⟩, step118416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118417⟩, True.intro⟩, step118418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118419 : Forces 13 101 11 [1,0,4,0,6,0,8,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step276264 : Forces 13 101 13 [1,10,4,0,6,0,8,9,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276265 : Forces 13 101 13 [1,10,4,12,6,0,8,9,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step361561 : Forces 13 101 14 [1,10,4,0,6,12,8,9,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361562 : Forces 13 101 14 [1,10,4,13,6,12,8,9,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step361563 : Forces 13 101 14 [1,10,4,0,6,12,8,9,7,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276266 : Forces 13 101 13 [1,10,4,0,6,12,8,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step361561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276267 : Forces 13 101 13 [1,10,4,0,6,0,8,9,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step188669 : Forces 13 101 12 [1,10,4,0,6,0,8,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step276264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276265⟩, True.intro⟩, step276266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118420 : Forces 13 101 11 [1,10,4,0,6,0,8,9,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188669
  decide +kernel

theorem step118421 : Forces 13 101 11 [1,0,4,10,6,0,8,9,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step118422 : Forces 13 101 11 [1,0,4,0,6,10,8,9,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118423 : Forces 13 101 11 [1,0,4,0,6,0,8,9,7,10,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step64213 : Forces 13 101 10 [1,0,4,0,6,0,8,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step118419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118420⟩, True.intro⟩, step118421⟩, True.intro⟩, step118422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64214 : Forces 13 101 10 [1,0,4,0,6,0,8,0,7,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30326 : Forces 13 101 9 [1,0,4,0,6,0,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64210⟩, True.intro⟩, step64211⟩, True.intro⟩, step64212⟩, True.intro⟩, step64213⟩, True.intro⟩, step64214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64215 : Forces 13 101 10 [1,0,4,0,6,0,0,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step188670 : Forces 13 101 12 [1,9,4,0,6,0,0,8,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step188671 : Forces 13 101 12 [1,9,4,11,6,0,0,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step276268 : Forces 13 101 13 [1,9,4,0,6,11,0,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276269 : Forces 13 101 13 [1,9,4,12,6,11,0,8,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445471 : Forces 13 101 17 [1,9,4,0,6,11,12,8,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445472 : Forces 13 101 17 [1,9,4,16,6,11,12,8,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step445473 : Forces 13 101 17 [1,9,4,0,6,11,12,8,7,16,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step434892 : Forces 13 101 16 [1,9,4,0,6,11,12,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step445471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410241 : Forces 13 101 15 [1,9,4,0,6,11,12,8,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step434892
  decide +kernel

theorem step361564 : Forces 13 101 14 [1,9,4,0,6,11,12,8,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410241
  decide +kernel

theorem step276270 : Forces 13 101 13 [1,9,4,0,6,11,12,8,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361564
  decide +kernel

theorem step276271 : Forces 13 101 13 [1,9,4,0,6,11,0,8,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188672 : Forces 13 101 12 [1,9,4,0,6,11,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step276268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276269⟩, True.intro⟩, True.intro⟩, step276270⟩, True.intro⟩, True.intro⟩, step276271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276272 : Forces 13 101 13 [1,9,4,0,6,0,11,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276273 : Forces 13 101 13 [1,9,4,12,6,0,11,8,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step445474 : Forces 13 101 17 [1,9,4,0,6,12,11,8,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445475 : Forces 13 101 17 [1,9,4,16,6,12,11,8,7,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step445476 : Forces 13 101 17 [1,9,4,0,6,12,11,8,7,16,2,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step434893 : Forces 13 101 16 [1,9,4,0,6,12,11,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step445474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410242 : Forces 13 101 15 [1,9,4,0,6,12,11,8,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step434893
  decide +kernel

theorem step361565 : Forces 13 101 14 [1,9,4,0,6,12,11,8,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410242
  decide +kernel

theorem step276274 : Forces 13 101 13 [1,9,4,0,6,12,11,8,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361565
  decide +kernel

theorem step276275 : Forces 13 101 13 [1,9,4,0,6,0,11,8,7,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188673 : Forces 13 101 12 [1,9,4,0,6,0,11,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step276272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276273⟩, True.intro⟩, step276274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188674 : Forces 13 101 12 [1,9,4,0,6,0,0,8,7,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118424 : Forces 13 101 11 [1,9,4,0,6,0,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step188670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188671⟩, True.intro⟩, step188672⟩, step188673⟩, True.intro⟩, True.intro⟩, step188674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64216 : Forces 13 101 10 [1,9,4,0,6,0,0,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118424
  decide +kernel

theorem step64217 : Forces 13 101 10 [1,0,4,9,6,0,0,8,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step64218 : Forces 13 101 10 [1,0,4,0,6,9,0,8,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step118425 : Forces 13 101 11 [1,0,4,0,6,0,9,8,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118426 : Forces 13 101 11 [1,10,4,0,6,0,9,8,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118427 : Forces 13 101 11 [1,0,4,10,6,0,9,8,7,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a90448314318818c3162882)] ?_
  decide +kernel

theorem step118428 : Forces 13 101 11 [1,0,4,0,6,10,9,8,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118429 : Forces 13 101 11 [1,0,4,0,6,0,9,8,7,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64219 : Forces 13 101 10 [1,0,4,0,6,0,9,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step118425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118426⟩, True.intro⟩, step118427⟩, True.intro⟩, step118428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64220 : Forces 13 101 10 [1,0,4,0,6,0,0,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30327 : Forces 13 101 9 [1,0,4,0,6,0,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step64215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64216⟩, True.intro⟩, step64217⟩, True.intro⟩, step64218⟩, step64219⟩, True.intro⟩, True.intro⟩, step64220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30328 : Forces 13 101 9 [1,0,4,0,6,0,0,0,7,8,2,3] [] Required := by
  refine priced 10003 [(556,p 0xca6990628d1883162882),(555,p 0x9a688e628b1483122082),(556,p 0x9a278e628910830e1882)] ?_
  decide +kernel

theorem step13955 : Forces 13 101 8 [1,0,4,0,6,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30323⟩, True.intro⟩, step30324⟩, True.intro⟩, step30325⟩, step30326⟩, step30327⟩, True.intro⟩, step30328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30329 : Forces 13 101 9 [1,0,4,0,6,0,0,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step30330 : Forces 13 101 9 [1,8,4,0,6,0,0,0,0,7,2,3] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step30331 : Forces 13 101 9 [1,0,4,8,6,0,0,0,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step30332 : Forces 13 101 9 [1,0,4,0,6,8,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(102,p 0x1965320e60e728d1883162882),(1735,p 0x194d120e60e728d14830e1882),(306,p 0x9a239ce10840e1882),(102,p 0x4d11ce70e1882),(306,p 0x111ce70a1082),(1531,p 0x4210)] ?_
  decide +kernel

theorem step30333 : Forces 13 101 9 [1,0,4,0,6,0,8,0,0,7,2,3] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882),(1,p 0x4210)] ?_
  decide +kernel

theorem step118430 : Forces 13 101 11 [1,0,4,0,6,0,0,8,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step118431 : Forces 13 101 11 [1,10,4,0,6,0,0,8,0,7,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468c41852082902),(666,p 0x2e4a5044f18c5162106),(1334,p 0x12948f3463142108)] ?_
  decide +kernel

theorem step118432 : Forces 13 101 11 [1,0,4,10,6,0,0,8,0,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step188675 : Forces 13 101 12 [1,0,4,0,6,10,0,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step188676 : Forces 13 101 12 [1,11,4,0,6,10,0,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188677 : Forces 13 101 12 [1,0,4,11,6,10,0,8,0,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step361566 : Forces 13 101 14 [1,0,4,0,6,10,11,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step434894 : Forces 13 101 16 [1,13,4,0,6,10,11,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step434895 : Forces 13 101 16 [1,13,4,15,6,10,11,8,0,7,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step434896 : Forces 13 101 16 [1,13,4,0,6,10,11,8,15,7,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step410243 : Forces 13 101 15 [1,13,4,0,6,10,11,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step434894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361567 : Forces 13 101 14 [1,13,4,0,6,10,11,8,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step410243
  decide +kernel

theorem step361568 : Forces 13 101 14 [1,0,4,13,6,10,11,8,0,7,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step361569 : Forces 13 101 14 [1,0,4,0,6,10,11,8,13,7,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step276276 : Forces 13 101 13 [1,0,4,0,6,10,11,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step361566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361567⟩, True.intro⟩, step361568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188678 : Forces 13 101 12 [1,0,4,0,6,10,11,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step276276
  decide +kernel

theorem step188679 : Forces 13 101 12 [1,0,4,0,6,10,0,8,11,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step118433 : Forces 13 101 11 [1,0,4,0,6,10,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step188675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188676⟩, True.intro⟩, step188677⟩, True.intro⟩, True.intro⟩, step188678⟩, True.intro⟩, step188679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188680 : Forces 13 101 12 [1,0,4,0,6,0,10,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188681 : Forces 13 101 12 [1,11,4,0,6,0,10,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188682 : Forces 13 101 12 [1,0,4,11,6,0,10,8,0,7,2,3] [] Required := by
  refine priced 5000 [(357,p 0x64c4a05a4e448314398818c3162882),(536,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step361570 : Forces 13 101 14 [1,0,4,0,6,11,10,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361571 : Forces 13 101 14 [1,13,4,0,6,11,10,8,0,7,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step361572 : Forces 13 101 14 [1,0,4,13,6,11,10,8,0,7,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step361573 : Forces 13 101 14 [1,0,4,0,6,11,10,8,13,7,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step276277 : Forces 13 101 13 [1,0,4,0,6,11,10,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step361570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361571⟩, True.intro⟩, step361572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188683 : Forces 13 101 12 [1,0,4,0,6,11,10,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step276277
  decide +kernel

theorem step188684 : Forces 13 101 12 [1,0,4,0,6,0,10,8,11,7,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step118434 : Forces 13 101 11 [1,0,4,0,6,0,10,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step188680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188681⟩, True.intro⟩, step188682⟩, True.intro⟩, step188683⟩, True.intro⟩, True.intro⟩, step188684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118435 : Forces 13 101 11 [1,0,4,0,6,0,0,8,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step64221 : Forces 13 101 10 [1,0,4,0,6,0,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step118430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118431⟩, True.intro⟩, step118432⟩, True.intro⟩, step118433⟩, step118434⟩, True.intro⟩, step118435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30334 : Forces 13 101 9 [1,0,4,0,6,0,0,8,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64221
  decide +kernel

theorem step30335 : Forces 13 101 9 [1,0,4,0,6,0,0,0,8,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13956 : Forces 13 101 8 [1,0,4,0,6,0,0,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30330⟩, True.intro⟩, step30331⟩, True.intro⟩, step30332⟩, step30333⟩, step30334⟩, step30335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13957 : Forces 13 101 8 [1,0,4,0,0,6,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step13958 : Forces 13 101 8 [1,7,4,0,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194d33c73986922106),(3334,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step30336 : Forces 13 101 9 [1,0,4,7,0,6,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step30337 : Forces 13 101 9 [1,8,4,7,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x6574d120e61a2948),(1111,p 0x174d33c7398314a),(1111,p 0x5d344739c314a),(2223,p 0x1344739c294a)] ?_
  decide +kernel

theorem step30338 : Forces 13 101 9 [1,0,4,7,8,6,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step30339 : Forces 13 101 9 [1,0,4,7,0,6,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e21061e314814a3122082)] ?_
  decide +kernel

theorem step64222 : Forces 13 101 10 [1,0,4,7,0,6,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64223 : Forces 13 101 10 [1,9,4,7,0,6,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1964c4a0992730f18a40c51852882942),(666,p 0x32992941320e61a2948),(667,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step64224 : Forces 13 101 10 [1,0,4,7,9,6,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step118436 : Forces 13 101 11 [1,0,4,7,0,6,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118437 : Forces 13 101 11 [1,10,4,7,0,6,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118438 : Forces 13 101 11 [1,0,4,7,10,6,9,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step118439 : Forces 13 101 11 [1,0,4,7,0,6,9,8,10,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x32629231481e314818a3122082),(625,p 0x1931491e314818a3122082),(209,p 0x1931491a314814a3122082),(625,p 0x192d491a314814a3122082)] ?_
  decide +kernel

theorem step118440 : Forces 13 101 11 [1,0,4,7,0,6,9,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64225 : Forces 13 101 10 [1,0,4,7,0,6,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step118436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118437⟩, True.intro⟩, True.intro⟩, step118438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118439⟩, step118440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64226 : Forces 13 101 10 [1,0,4,7,0,6,0,8,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a41324e61e314818a3162882),(385,p 0x19314916a41324e61e314818a3122082),(385,p 0xc98a49324e61e314818a3122082),(384,p 0xc98a49324e61a314818a3122082),(257,p 0xf1ce60e1882)] ?_
  decide +kernel

theorem step64227 : Forces 13 101 10 [1,0,4,7,0,6,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step30340 : Forces 13 101 9 [1,0,4,7,0,6,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64223⟩, True.intro⟩, True.intro⟩, step64224⟩, True.intro⟩, step64225⟩, True.intro⟩, step64226⟩, step64227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30341 : Forces 13 101 9 [1,0,4,7,0,6,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step30342 : Forces 13 101 9 [1,0,4,7,0,6,0,0,0,8,2,3] [] Required := by
  refine priced 10002 [(1364,p 0x195d120e61e314818a3122082),(151,p 0x9a288e730d14a40e1882),(152,p 0x134511ce60e1882),(151,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step13959 : Forces 13 101 8 [1,0,4,7,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30337⟩, True.intro⟩, True.intro⟩, step30338⟩, True.intro⟩, step30339⟩, step30340⟩, step30341⟩, step30342⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
