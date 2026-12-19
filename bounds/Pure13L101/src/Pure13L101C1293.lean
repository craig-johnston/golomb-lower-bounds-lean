import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16970 : Forces 13 101 8 [1,5,4,0,0,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a278a41852082902),(1,p 0x196594c941c89e68841842082102),(1,p 0x196534c841c79a2908)] ?_
  decide +kernel

theorem step16971 : Forces 13 101 8 [1,5,4,7,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step37922 : Forces 13 101 9 [1,5,4,0,7,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step37923 : Forces 13 101 9 [1,5,4,8,7,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step37924 : Forces 13 101 9 [1,5,4,0,7,8,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0x659659310718830a41488e41872083902),(185,p 0x659659290714830941488e41872083902),(463,p 0x32caa89083884183108),(741,p 0x6554c84202108),(926,p 0xcaa4a52)] ?_
  decide +kernel

theorem step37925 : Forces 13 101 9 [1,5,4,0,7,0,3,8,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65954a4a0524e44831458a41842082102),(2,p 0x32a9294863182108)] ?_
  decide +kernel

theorem step218050 : Forces 13 101 12 [1,5,4,0,7,0,3,0,8,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step218051 : Forces 13 101 12 [1,5,4,11,7,0,3,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step218052 : Forces 13 101 12 [1,5,4,0,7,11,3,0,8,0,0,2] [] Required := by
  refine priced 10000 [(909,p 0x32c98a495290712830841478c41852082902),(1818,p 0x64a5284210),(455,p 0x325294)] ?_
  decide +kernel

theorem step218053 : Forces 13 101 12 [1,5,4,0,7,0,3,11,8,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x32c98a48a520528e4c931468a41852082902),(2,p 0x32c98a48a520528e4c831458a41852082902),(1,p 0x64a528398c)] ?_
  decide +kernel

theorem step311200 : Forces 13 101 13 [1,5,4,0,7,0,3,0,8,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step311201 : Forces 13 101 13 [1,5,4,12,7,0,3,0,8,11,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step311202 : Forces 13 101 13 [1,5,4,0,7,12,3,0,8,11,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step311203 : Forces 13 101 13 [1,5,4,0,7,0,3,12,8,11,0,2] [] Required := by
  refine priced 9998 [(385,p 0x64c5a862d24c831458a41852082902),(769,p 0x64c5a862d24c831458a41842082102),(384,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step382567 : Forces 13 101 14 [1,5,4,0,7,0,3,0,8,11,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step382568 : Forces 13 101 14 [1,5,4,13,7,0,3,0,8,11,12,2] [] Required := by
  refine collision 0 4 9 11 23 ?_
  decide +kernel

theorem step382569 : Forces 13 101 14 [1,5,4,0,7,13,3,0,8,11,12,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step382570 : Forces 13 101 14 [1,5,4,0,7,0,3,13,8,11,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step311204 : Forces 13 101 13 [1,5,4,0,7,0,3,0,8,11,12,2] [] Required := by
  refine splitGap ?_ step382567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382568⟩, True.intro⟩, step382569⟩, True.intro⟩, step382570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218054 : Forces 13 101 12 [1,5,4,0,7,0,3,0,8,11,0,2] [] Required := by
  refine splitGap ?_ step311200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311201⟩, True.intro⟩, step311202⟩, True.intro⟩, step311203⟩, True.intro⟩, True.intro⟩, step311204⟩, True.intro⟩
  decide +kernel

theorem step311205 : Forces 13 101 13 [1,5,4,0,7,0,3,0,8,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311206 : Forces 13 101 13 [1,5,4,12,7,0,3,0,8,0,11,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311207 : Forces 13 101 13 [1,5,4,0,7,12,3,0,8,0,11,2] [] Required := by
  refine priced 11 [(1,p 0xc98a495290712830841478c41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step311208 : Forces 13 101 13 [1,5,4,0,7,0,3,12,8,0,11,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98a48a520528e4c831468a41852082902),(556,p 0xa528398c)] ?_
  decide +kernel

theorem step421323 : Forces 13 101 15 [1,5,4,0,7,0,3,0,8,12,11,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421324 : Forces 13 101 15 [1,5,4,14,7,0,3,0,8,12,11,2] [] Required := by
  refine collision 2 5 9 12 25 ?_
  decide +kernel

theorem step439788 : Forces 13 101 16 [1,5,4,0,7,14,3,0,8,12,11,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439789 : Forces 13 101 16 [1,5,4,15,7,14,3,0,8,12,11,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step439790 : Forces 13 101 16 [1,5,4,0,7,14,3,15,8,12,11,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step421325 : Forces 13 101 15 [1,5,4,0,7,14,3,0,8,12,11,2] [] Required := by
  refine splitGap ?_ step439788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421326 : Forces 13 101 15 [1,5,4,0,7,0,3,14,8,12,11,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step382571 : Forces 13 101 14 [1,5,4,0,7,0,3,0,8,12,11,2] [] Required := by
  refine splitGap ?_ step421323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421324⟩, True.intro⟩, step421325⟩, True.intro⟩, step421326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311209 : Forces 13 101 13 [1,5,4,0,7,0,3,0,8,12,11,2] [] Required := by
  refine advance 10 12 ?_ step382571
  decide +kernel

theorem step218055 : Forces 13 101 12 [1,5,4,0,7,0,3,0,8,0,11,2] [] Required := by
  refine splitGap ?_ step311205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311206⟩, True.intro⟩, step311207⟩, True.intro⟩, step311208⟩, True.intro⟩, step311209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140365 : Forces 13 101 11 [1,5,4,0,7,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step218050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218051⟩, True.intro⟩, step218052⟩, True.intro⟩, step218053⟩, True.intro⟩, step218054⟩, step218055⟩, True.intro⟩
  decide +kernel

theorem step79782 : Forces 13 101 10 [1,5,4,0,7,0,3,0,8,0,0,2] [] Required := by
  refine advance 0 3 ?_ step140365
  decide +kernel

theorem step37926 : Forces 13 101 9 [1,5,4,0,7,0,3,0,8,0,0,2] [] Required := by
  refine advance 1 3 ?_ step79782
  decide +kernel

theorem step218056 : Forces 13 101 12 [1,5,4,0,7,0,3,0,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step218057 : Forces 13 101 12 [1,5,4,11,7,0,3,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step218058 : Forces 13 101 12 [1,5,4,0,7,11,3,0,0,8,0,2] [] Required := by
  refine priced 5000 [(357,p 0x3262d4655290712830841478c41852082902),(536,p 0x3262d45512107122106),(357,p 0xc5ac9a2420e)] ?_
  decide +kernel

theorem step218059 : Forces 13 101 12 [1,5,4,0,7,0,3,11,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x18b5894a4398c)] ?_
  decide +kernel

theorem step311210 : Forces 13 101 13 [1,5,4,0,7,0,3,0,11,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step311211 : Forces 13 101 13 [1,5,4,12,7,0,3,0,11,8,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step311212 : Forces 13 101 13 [1,5,4,0,7,12,3,0,11,8,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step311213 : Forces 13 101 13 [1,5,4,0,7,0,3,12,11,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244831458a41852082902),(1,p 0xc5ac398c)] ?_
  decide +kernel

theorem step382572 : Forces 13 101 14 [1,5,4,0,7,0,3,0,11,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step382573 : Forces 13 101 14 [1,5,4,13,7,0,3,0,11,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step382574 : Forces 13 101 14 [1,5,4,0,7,13,3,0,11,8,12,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step382575 : Forces 13 101 14 [1,5,4,0,7,0,3,13,11,8,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step311214 : Forces 13 101 13 [1,5,4,0,7,0,3,0,11,8,12,2] [] Required := by
  refine splitGap ?_ step382572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382573⟩, True.intro⟩, step382574⟩, True.intro⟩, step382575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218060 : Forces 13 101 12 [1,5,4,0,7,0,3,0,11,8,0,2] [] Required := by
  refine splitGap ?_ step311210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311211⟩, True.intro⟩, step311212⟩, True.intro⟩, step311213⟩, True.intro⟩, True.intro⟩, step311214⟩, True.intro⟩
  decide +kernel

theorem step311215 : Forces 13 101 13 [1,5,4,0,7,0,3,0,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step311216 : Forces 13 101 13 [1,5,4,12,7,0,3,0,0,8,11,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step311217 : Forces 13 101 13 [1,5,4,0,7,12,3,0,0,8,11,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step311218 : Forces 13 101 13 [1,5,4,0,7,0,3,12,0,8,11,2] [] Required := by
  refine priced 20 [(1,p 0x64a4a0524e44831458a41852082902),(2,p 0x5494a04a4e44731458a41842082102),(4,p 0x94a4318c)] ?_
  decide +kernel

theorem step421327 : Forces 13 101 15 [1,5,4,0,7,0,3,0,12,8,11,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421328 : Forces 13 101 15 [1,5,4,14,7,0,3,0,12,8,11,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step421329 : Forces 13 101 15 [1,5,4,0,7,14,3,0,12,8,11,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step421330 : Forces 13 101 15 [1,5,4,0,7,0,3,14,12,8,11,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902)] ?_
  decide +kernel

theorem step382576 : Forces 13 101 14 [1,5,4,0,7,0,3,0,12,8,11,2] [] Required := by
  refine splitGap ?_ step421327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421328⟩, True.intro⟩, step421329⟩, True.intro⟩, step421330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311219 : Forces 13 101 13 [1,5,4,0,7,0,3,0,12,8,11,2] [] Required := by
  refine advance 10 12 ?_ step382576
  decide +kernel

theorem step218061 : Forces 13 101 12 [1,5,4,0,7,0,3,0,0,8,11,2] [] Required := by
  refine splitGap ?_ step311215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311216⟩, True.intro⟩, step311217⟩, True.intro⟩, step311218⟩, step311219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140366 : Forces 13 101 11 [1,5,4,0,7,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step218056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218057⟩, True.intro⟩, step218058⟩, True.intro⟩, step218059⟩, step218060⟩, True.intro⟩, step218061⟩, True.intro⟩
  decide +kernel

theorem step79783 : Forces 13 101 10 [1,5,4,0,7,0,3,0,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step140366
  decide +kernel

theorem step37927 : Forces 13 101 9 [1,5,4,0,7,0,3,0,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step79783
  decide +kernel

theorem step37928 : Forces 13 101 9 [1,5,4,0,7,0,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step16972 : Forces 13 101 8 [1,5,4,0,7,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37923⟩, True.intro⟩, step37924⟩, True.intro⟩, step37925⟩, step37926⟩, step37927⟩, step37928⟩, True.intro⟩
  decide +kernel

theorem step16973 : Forces 13 101 8 [1,5,4,0,0,7,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 10 ?_
  decide +kernel

theorem step16974 : Forces 13 101 8 [1,5,4,0,0,0,3,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 10 ?_
  decide +kernel

theorem step37929 : Forces 13 101 9 [1,5,4,0,0,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step37930 : Forces 13 101 9 [1,5,4,8,0,0,3,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step218062 : Forces 13 101 12 [1,5,4,0,8,0,3,0,7,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step218063 : Forces 13 101 12 [1,5,4,11,8,0,3,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step218064 : Forces 13 101 12 [1,5,4,0,8,11,3,0,7,0,0,2] [] Required := by
  refine priced 10000 [(909,p 0x32c98a495290712830841478c41852082902),(1818,p 0x64a5284210),(455,p 0x325294)] ?_
  decide +kernel

theorem step218065 : Forces 13 101 12 [1,5,4,0,8,0,3,11,7,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x32c98a48a520528e4c931468a41852082902),(2,p 0x32c98a48a520528e4c831458a41852082902),(1,p 0x64a528398c)] ?_
  decide +kernel

theorem step311220 : Forces 13 101 13 [1,5,4,0,8,0,3,0,7,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step311221 : Forces 13 101 13 [1,5,4,12,8,0,3,0,7,11,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step311222 : Forces 13 101 13 [1,5,4,0,8,12,3,0,7,11,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step311223 : Forces 13 101 13 [1,5,4,0,8,0,3,12,7,11,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244831458a41852082902),(1,p 0xc5ac398c)] ?_
  decide +kernel

theorem step382577 : Forces 13 101 14 [1,5,4,0,8,0,3,0,7,11,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step382578 : Forces 13 101 14 [1,5,4,13,8,0,3,0,7,11,12,2] [] Required := by
  refine collision 2 5 9 12 25 ?_
  decide +kernel

theorem step439791 : Forces 13 101 16 [1,5,4,0,8,13,3,0,7,11,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439792 : Forces 13 101 16 [1,5,4,15,8,13,3,0,7,11,12,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step439793 : Forces 13 101 16 [1,5,4,0,8,13,3,15,7,11,12,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step421331 : Forces 13 101 15 [1,5,4,0,8,13,3,0,7,11,12,2] [] Required := by
  refine splitGap ?_ step439791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382579 : Forces 13 101 14 [1,5,4,0,8,13,3,0,7,11,12,2] [] Required := by
  refine advance 10 12 ?_ step421331
  decide +kernel

theorem step382580 : Forces 13 101 14 [1,5,4,0,8,0,3,13,7,11,12,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step311224 : Forces 13 101 13 [1,5,4,0,8,0,3,0,7,11,12,2] [] Required := by
  refine splitGap ?_ step382577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382578⟩, True.intro⟩, step382579⟩, True.intro⟩, step382580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218066 : Forces 13 101 12 [1,5,4,0,8,0,3,0,7,11,0,2] [] Required := by
  refine splitGap ?_ step311220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311221⟩, True.intro⟩, step311222⟩, True.intro⟩, step311223⟩, True.intro⟩, True.intro⟩, step311224⟩, True.intro⟩
  decide +kernel

theorem step311225 : Forces 13 101 13 [1,5,4,0,8,0,3,0,7,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311226 : Forces 13 101 13 [1,5,4,12,8,0,3,0,7,0,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step421332 : Forces 13 101 15 [1,5,4,0,8,12,3,0,7,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421333 : Forces 13 101 15 [1,5,4,14,8,12,3,0,7,0,11,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step421334 : Forces 13 101 15 [1,5,4,0,8,12,3,14,7,0,11,2] [] Required := by
  refine priced 10002 [(1667,p 0x64a52458a41842082102),(3333,p 0x5294)] ?_
  decide +kernel

theorem step447375 : Forces 13 101 17 [1,5,4,0,8,12,3,0,7,14,11,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step447376 : Forces 13 101 17 [1,5,4,16,8,12,3,0,7,14,11,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step447377 : Forces 13 101 17 [1,5,4,0,8,12,3,16,7,14,11,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step439794 : Forces 13 101 16 [1,5,4,0,8,12,3,0,7,14,11,2] [] Required := by
  refine splitGap ?_ step447375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421335 : Forces 13 101 15 [1,5,4,0,8,12,3,0,7,14,11,2] [] Required := by
  refine advance 5 7 ?_ step439794
  decide +kernel

theorem step382581 : Forces 13 101 14 [1,5,4,0,8,12,3,0,7,0,11,2] [] Required := by
  refine splitGap ?_ step421332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421334⟩, True.intro⟩, step421335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311227 : Forces 13 101 13 [1,5,4,0,8,12,3,0,7,0,11,2] [] Required := by
  refine advance 10 12 ?_ step382581
  decide +kernel

theorem step311228 : Forces 13 101 13 [1,5,4,0,8,0,3,12,7,0,11,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98a48a520528e4c831468a41852082902),(556,p 0xa528398c)] ?_
  decide +kernel

theorem step421336 : Forces 13 101 15 [1,5,4,0,8,0,3,0,7,12,11,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421337 : Forces 13 101 15 [1,5,4,14,8,0,3,0,7,12,11,2] [] Required := by
  refine collision 1 4 9 11 23 ?_
  decide +kernel

theorem step421338 : Forces 13 101 15 [1,5,4,0,8,14,3,0,7,12,11,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step421339 : Forces 13 101 15 [1,5,4,0,8,0,3,14,7,12,11,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step382582 : Forces 13 101 14 [1,5,4,0,8,0,3,0,7,12,11,2] [] Required := by
  refine splitGap ?_ step421336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421337⟩, True.intro⟩, step421338⟩, True.intro⟩, step421339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311229 : Forces 13 101 13 [1,5,4,0,8,0,3,0,7,12,11,2] [] Required := by
  refine advance 10 12 ?_ step382582
  decide +kernel

theorem step218067 : Forces 13 101 12 [1,5,4,0,8,0,3,0,7,0,11,2] [] Required := by
  refine splitGap ?_ step311225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311226⟩, True.intro⟩, step311227⟩, True.intro⟩, step311228⟩, True.intro⟩, step311229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140367 : Forces 13 101 11 [1,5,4,0,8,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step218062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218063⟩, True.intro⟩, step218064⟩, True.intro⟩, step218065⟩, True.intro⟩, step218066⟩, step218067⟩, True.intro⟩
  decide +kernel

theorem step79784 : Forces 13 101 10 [1,5,4,0,8,0,3,0,7,0,0,2] [] Required := by
  refine advance 0 3 ?_ step140367
  decide +kernel

theorem step37931 : Forces 13 101 9 [1,5,4,0,8,0,3,0,7,0,0,2] [] Required := by
  refine advance 1 3 ?_ step79784
  decide +kernel

theorem step37932 : Forces 13 101 9 [1,5,4,0,0,8,3,0,7,0,0,2] [] Required := by
  refine priced 10003 [(93,p 0x659314932620e29062678e41872083902),(185,p 0x65931492a520e25062278c41852082902),(463,p 0x65931492a4a0e25061e58a41842082102),(740,p 0x6592949264a0e21061e58841842082102),(1112,p 0x64a528294a)] ?_
  decide +kernel

theorem step37933 : Forces 13 101 9 [1,5,4,0,0,0,3,8,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314914a40a51c99e58a41842082102),(2,p 0x19294a1e5922106)] ?_
  decide +kernel

theorem step37934 : Forces 13 101 9 [1,5,4,0,0,0,3,0,7,8,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step37935 : Forces 13 101 9 [1,5,4,0,0,0,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step16975 : Forces 13 101 8 [1,5,4,0,0,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step37929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37930⟩, step37931⟩, step37932⟩, True.intro⟩, step37933⟩, True.intro⟩, step37934⟩, step37935⟩, True.intro⟩
  decide +kernel

theorem step37936 : Forces 13 101 9 [1,5,4,0,0,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step37937 : Forces 13 101 9 [1,5,4,8,0,0,3,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step218068 : Forces 13 101 12 [1,5,4,0,8,0,3,0,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step218069 : Forces 13 101 12 [1,5,4,11,8,0,3,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step218070 : Forces 13 101 12 [1,5,4,0,8,11,3,0,0,7,0,2] [] Required := by
  refine priced 5000 [(357,p 0x3262d4655290712830841478c41852082902),(536,p 0x3262d45512107122106),(357,p 0xc5ac9a2420e)] ?_
  decide +kernel

theorem step218071 : Forces 13 101 12 [1,5,4,0,8,0,3,11,0,7,0,2] [] Required := by
  refine priced 10002 [(714,p 0x3262d464a4a0524e44831458a41852082902),(715,p 0x3262d45494a04a4e44731458a41842082102),(714,p 0x18b5894a4398c),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step311230 : Forces 13 101 13 [1,5,4,0,8,0,3,0,11,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step311231 : Forces 13 101 13 [1,5,4,12,8,0,3,0,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step382583 : Forces 13 101 14 [1,5,4,0,8,12,3,0,11,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step382584 : Forces 13 101 14 [1,5,4,13,8,12,3,0,11,7,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step382585 : Forces 13 101 14 [1,5,4,0,8,12,3,13,11,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a468a41852082902),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step382586 : Forces 13 101 14 [1,5,4,0,8,12,3,0,11,7,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step311232 : Forces 13 101 13 [1,5,4,0,8,12,3,0,11,7,0,2] [] Required := by
  refine splitGap ?_ step382583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382585⟩, True.intro⟩, True.intro⟩, step382586⟩, True.intro⟩
  decide +kernel

theorem step311233 : Forces 13 101 13 [1,5,4,0,8,0,3,12,11,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244831458a41852082902),(1,p 0xc5ac398c)] ?_
  decide +kernel

theorem step311234 : Forces 13 101 13 [1,5,4,0,8,0,3,0,11,7,12,2] [] Required := by
  refine priced 9999 [(833,p 0x2a520e44731458a41852082902),(1667,p 0x890838f18c5122106),(833,p 0x8420318c)] ?_
  decide +kernel

theorem step218072 : Forces 13 101 12 [1,5,4,0,8,0,3,0,11,7,0,2] [] Required := by
  refine splitGap ?_ step311230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311231⟩, True.intro⟩, step311232⟩, True.intro⟩, step311233⟩, True.intro⟩, True.intro⟩, step311234⟩, True.intro⟩
  decide +kernel

theorem step218073 : Forces 13 101 12 [1,5,4,0,8,0,3,0,0,7,11,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e1cc6122106)] ?_
  decide +kernel

theorem step140368 : Forces 13 101 11 [1,5,4,0,8,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step218068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218069⟩, True.intro⟩, step218070⟩, True.intro⟩, step218071⟩, step218072⟩, True.intro⟩, step218073⟩, True.intro⟩
  decide +kernel

theorem step79785 : Forces 13 101 10 [1,5,4,0,8,0,3,0,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step140368
  decide +kernel

theorem step37938 : Forces 13 101 9 [1,5,4,0,8,0,3,0,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step79785
  decide +kernel

theorem step37939 : Forces 13 101 9 [1,5,4,0,0,8,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cae520e29062278e41862083102),(1191,p 0x64c5a8aa6420e21061e48841842082102),(119,p 0x325ad45484206922106),(1190,p 0x62d64c8420294a),(1072,p 0x4a52)] ?_
  decide +kernel

theorem step37940 : Forces 13 101 9 [1,5,4,0,0,0,3,8,0,7,0,2] [] Required := by
  refine priced 10 [(2,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc5ac294a)] ?_
  decide +kernel

theorem step37941 : Forces 13 101 9 [1,5,4,0,0,0,3,0,8,7,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step37942 : Forces 13 101 9 [1,5,4,0,0,0,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step16976 : Forces 13 101 8 [1,5,4,0,0,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step37936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37937⟩, step37938⟩, step37939⟩, True.intro⟩, step37940⟩, step37941⟩, True.intro⟩, step37942⟩, True.intro⟩
  decide +kernel

theorem step16977 : Forces 13 101 8 [1,5,4,0,0,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step7817 : Forces 13 101 7 [1,5,4,0,0,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step16970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16971⟩, step16972⟩, step16973⟩, True.intro⟩, step16974⟩, step16975⟩, step16976⟩, step16977⟩, True.intro⟩
  decide +kernel

theorem step3054 : Forces 13 101 6 [1,5,4,0,0,0,3,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step7817
  decide +kernel

theorem step3055 : Forces 13 101 6 [1,0,4,5,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(263,p 0x1965964c41c9a241481ca3162882),(848,p 0x196594c941c89e314814a3122082),(29,p 0x196554c941c89e314814a3122082),(117,p 0x196554c941c89a294814a3122082),(176,p 0x196554c941c896294814a3122082),(29,p 0x196554c841c896294814a3122082),(117,p 0xcb29a2420e44b14a4122082)] ?_
  decide +kernel

end Pure13L101
