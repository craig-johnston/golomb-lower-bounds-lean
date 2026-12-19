import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27389 : Forces 13 101 9 [1,5,7,0,4,0,2,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step27390 : Forces 13 101 9 [1,5,7,8,4,0,2,0,0,0,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step27391 : Forces 13 101 9 [1,5,7,0,4,8,2,0,0,0,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step27392 : Forces 13 101 9 [1,5,7,0,4,0,2,8,0,0,0,3] [] Required := by
  refine priced 9998 [(357,p 0x65964a4a0524e44831478a41852082902),(357,p 0x6595ca4a0524e44831478a41852082902),(357,p 0x6595ca4a0524e44831458a41852082902),(2143,p 0x195494a4318c)] ?_
  decide +kernel

theorem step59132 : Forces 13 101 10 [1,5,7,0,4,0,2,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59133 : Forces 13 101 10 [1,5,7,9,4,0,2,0,8,0,0,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step59134 : Forces 13 101 10 [1,5,7,0,4,9,2,0,8,0,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step59135 : Forces 13 101 10 [1,5,7,0,4,0,2,9,8,0,0,3] [] Required := by
  refine priced 10003 [(351,p 0x32c98a48c520628e4c931478a41852082902),(351,p 0x32c98a48a520528e4c931478a41852082902),(351,p 0x32c98a48a520528e4c831458a41852082902),(175,p 0x3252943c63142108)] ?_
  decide +kernel

theorem step111558 : Forces 13 101 11 [1,5,7,0,4,0,2,0,8,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step111559 : Forces 13 101 11 [1,5,7,10,4,0,2,0,8,9,0,3] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step111560 : Forces 13 101 11 [1,5,7,0,4,10,2,0,8,9,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111561 : Forces 13 101 11 [1,5,7,0,4,0,2,10,8,9,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step111562 : Forces 13 101 11 [1,5,7,0,4,0,2,0,8,9,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step59136 : Forces 13 101 10 [1,5,7,0,4,0,2,0,8,9,0,3] [] Required := by
  refine splitGap ?_ step111558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111559⟩, True.intro⟩, step111560⟩, True.intro⟩, step111561⟩, True.intro⟩, True.intro⟩, step111562⟩, True.intro⟩
  decide +kernel

theorem step59137 : Forces 13 101 10 [1,5,7,0,4,0,2,0,8,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27393 : Forces 13 101 9 [1,5,7,0,4,0,2,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step59132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59133⟩, True.intro⟩, step59134⟩, True.intro⟩, step59135⟩, True.intro⟩, step59136⟩, step59137⟩, True.intro⟩
  decide +kernel

theorem step59138 : Forces 13 101 10 [1,5,7,0,4,0,2,0,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step59139 : Forces 13 101 10 [1,5,7,9,4,0,2,0,0,8,0,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step59140 : Forces 13 101 10 [1,5,7,0,4,9,2,0,0,8,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step59141 : Forces 13 101 10 [1,5,7,0,4,0,2,9,0,8,0,3] [] Required := by
  refine priced 10002 [(417,p 0x3262d464a4a0524e44831478a41852082902),(416,p 0x3262d464a4a0524e44831458a41852082902),(834,p 0xc98b51525281293911cc5162106),(833,p 0x62d6)] ?_
  decide +kernel

theorem step59142 : Forces 13 101 10 [1,5,7,0,4,0,2,0,9,8,0,3] [] Required := by
  refine priced 9999 [(769,p 0x3262d431692a520e44831468a41852082902),(769,p 0xc98b50b5a4992838f1cc5162106),(385,p 0x19316a22420e3c73142908)] ?_
  decide +kernel

theorem step59143 : Forces 13 101 10 [1,5,7,0,4,0,2,0,0,8,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27394 : Forces 13 101 9 [1,5,7,0,4,0,2,0,0,8,0,3] [] Required := by
  refine splitGap ?_ step59138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59139⟩, True.intro⟩, step59140⟩, True.intro⟩, step59141⟩, step59142⟩, True.intro⟩, step59143⟩, True.intro⟩
  decide +kernel

theorem step59144 : Forces 13 101 10 [1,5,7,0,4,0,2,0,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step59145 : Forces 13 101 10 [1,5,7,9,4,0,2,0,0,0,8,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step59146 : Forces 13 101 10 [1,5,7,0,4,9,2,0,0,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59147 : Forces 13 101 10 [1,5,7,0,4,0,2,9,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111563 : Forces 13 101 11 [1,5,7,0,4,0,2,0,9,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111564 : Forces 13 101 11 [1,5,7,10,4,0,2,0,9,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step111565 : Forces 13 101 11 [1,5,7,0,4,10,2,0,9,0,8,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111566 : Forces 13 101 11 [1,5,7,0,4,0,2,10,9,0,8,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step407742 : Forces 13 101 15 [1,5,7,0,4,0,2,0,9,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407743 : Forces 13 101 15 [1,5,7,14,4,0,2,0,9,10,8,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step407744 : Forces 13 101 15 [1,5,7,0,4,14,2,0,9,10,8,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step407745 : Forces 13 101 15 [1,5,7,0,4,0,2,14,9,10,8,3] [] Required := by
  refine priced 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step356693 : Forces 13 101 14 [1,5,7,0,4,0,2,0,9,10,8,3] [] Required := by
  refine splitGap ?_ step407742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407743⟩, True.intro⟩, step407744⟩, True.intro⟩, step407745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266995 : Forces 13 101 13 [1,5,7,0,4,0,2,0,9,10,8,3] [] Required := by
  refine advance 0 3 ?_ step356693
  decide +kernel

theorem step179065 : Forces 13 101 12 [1,5,7,0,4,0,2,0,9,10,8,3] [] Required := by
  refine advance 1 3 ?_ step266995
  decide +kernel

theorem step111567 : Forces 13 101 11 [1,5,7,0,4,0,2,0,9,10,8,3] [] Required := by
  refine advance 10 12 ?_ step179065
  decide +kernel

theorem step59148 : Forces 13 101 10 [1,5,7,0,4,0,2,0,9,0,8,3] [] Required := by
  refine splitGap ?_ step111563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111564⟩, True.intro⟩, step111565⟩, True.intro⟩, step111566⟩, True.intro⟩, step111567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111568 : Forces 13 101 11 [1,5,7,0,4,0,2,0,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step111569 : Forces 13 101 11 [1,5,7,10,4,0,2,0,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step111570 : Forces 13 101 11 [1,5,7,0,4,10,2,0,0,9,8,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111571 : Forces 13 101 11 [1,5,7,0,4,0,2,10,0,9,8,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step407746 : Forces 13 101 15 [1,5,7,0,4,0,2,0,10,9,8,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407747 : Forces 13 101 15 [1,5,7,14,4,0,2,0,10,9,8,3] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step407748 : Forces 13 101 15 [1,5,7,0,4,14,2,0,10,9,8,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step407749 : Forces 13 101 15 [1,5,7,0,4,0,2,14,10,9,8,3] [] Required := by
  refine priced 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step356694 : Forces 13 101 14 [1,5,7,0,4,0,2,0,10,9,8,3] [] Required := by
  refine splitGap ?_ step407746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407747⟩, True.intro⟩, step407748⟩, True.intro⟩, step407749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266996 : Forces 13 101 13 [1,5,7,0,4,0,2,0,10,9,8,3] [] Required := by
  refine advance 0 3 ?_ step356694
  decide +kernel

theorem step179066 : Forces 13 101 12 [1,5,7,0,4,0,2,0,10,9,8,3] [] Required := by
  refine advance 1 3 ?_ step266996
  decide +kernel

theorem step111572 : Forces 13 101 11 [1,5,7,0,4,0,2,0,10,9,8,3] [] Required := by
  refine advance 10 12 ?_ step179066
  decide +kernel

theorem step59149 : Forces 13 101 10 [1,5,7,0,4,0,2,0,0,9,8,3] [] Required := by
  refine splitGap ?_ step111568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111569⟩, True.intro⟩, step111570⟩, True.intro⟩, step111571⟩, step111572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27395 : Forces 13 101 9 [1,5,7,0,4,0,2,0,0,0,8,3] [] Required := by
  refine splitGap ?_ step59144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59145⟩, True.intro⟩, step59146⟩, True.intro⟩, step59147⟩, step59148⟩, step59149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12509 : Forces 13 101 8 [1,5,7,0,4,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step27389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27390⟩, True.intro⟩, step27391⟩, True.intro⟩, step27392⟩, step27393⟩, step27394⟩, step27395⟩, True.intro⟩
  decide +kernel

theorem step12510 : Forces 13 101 8 [1,5,0,7,4,0,2,0,0,0,0,3] [] Required := by
  refine priced 10003 [(167,p 0xcb2cb2620e54931441883c718838c2),(333,p 0xcb2cb2520e4c831439882c518828c2),(167,p 0xcb2caa520e44831439882c518828c2),(333,p 0xcb2caa4a0e44831439882c518828c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step12511 : Forces 13 101 8 [1,5,0,0,4,7,2,0,0,0,0,3] [] Required := by
  refine priced 10003 [(185,p 0xcb2cb2620e2d061482913c718838c2),(309,p 0xcb2cb2620e29061282913c718838c2),(741,p 0x32caa890838b1c318818c2),(123,p 0x32aaa89083891c318818c2)] ?_
  decide +kernel

theorem step27396 : Forces 13 101 9 [1,5,0,0,4,0,2,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step27397 : Forces 13 101 9 [1,5,8,0,4,0,2,7,0,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x6595ca4a0524e44831458a41852082902),(1,p 0x1965525281293911cc5162106),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step27398 : Forces 13 101 9 [1,5,0,8,4,0,2,7,0,0,0,3] [] Required := by
  refine priced 10001 [(69,p 0x65964c4a0624e549314498844818840c2),(139,p 0x65964c4a0624e54931449882c518828c2),(834,p 0x65964a4a0524e44831439882c518828c2),(625,p 0x2e5294),(2291,p 0x5ad6)] ?_
  decide +kernel

theorem step27399 : Forces 13 101 9 [1,5,0,0,4,8,2,7,0,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x65964c4a0624e312618929344818840c2),(29,p 0x65964c4a0624e312612929344818840c2),(86,p 0x65964c4a0624e312612928f3c718838c2),(891,p 0x19659252812938d24418820c2),(431,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step27400 : Forces 13 101 9 [1,5,0,0,4,0,2,7,8,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step27401 : Forces 13 101 9 [1,5,0,0,4,0,2,7,0,8,0,3] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8c98940c49ca9262913c518828c2),(463,p 0x64c5a8c94940a49c890628f2c518828c2),(186,p 0x64c5a8a92940949c890628b24318818c2),(1018,p 0xb5ac18c6),(1759,p 0x5ad6)] ?_
  decide +kernel

theorem step111573 : Forces 13 101 11 [1,5,0,0,4,0,2,7,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266997 : Forces 13 101 13 [1,5,10,0,4,0,2,7,0,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step266998 : Forces 13 101 13 [1,5,10,12,4,0,2,7,0,0,8,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step266999 : Forces 13 101 13 [1,5,10,0,4,12,2,7,0,0,8,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step267000 : Forces 13 101 13 [1,5,10,0,4,0,2,7,12,0,8,3] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step356695 : Forces 13 101 14 [1,5,10,0,4,0,2,7,0,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step356696 : Forces 13 101 14 [1,5,10,13,4,0,2,7,0,12,8,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step356697 : Forces 13 101 14 [1,5,10,0,4,13,2,7,0,12,8,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step356698 : Forces 13 101 14 [1,5,10,0,4,0,2,7,13,12,8,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step267001 : Forces 13 101 13 [1,5,10,0,4,0,2,7,0,12,8,3] [] Required := by
  refine splitGap ?_ step356695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356696⟩, True.intro⟩, step356697⟩, True.intro⟩, True.intro⟩, step356698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179067 : Forces 13 101 12 [1,5,10,0,4,0,2,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step266997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266998⟩, True.intro⟩, step266999⟩, True.intro⟩, True.intro⟩, step267000⟩, step267001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111574 : Forces 13 101 11 [1,5,10,0,4,0,2,7,0,0,8,3] [] Required := by
  refine advance 10 12 ?_ step179067
  decide +kernel

theorem step111575 : Forces 13 101 11 [1,5,0,10,4,0,2,7,0,0,8,3] [] Required := by
  refine priced 9997 [(357,p 0x1964b4a05a4e4c831441882c518828c2),(357,p 0x1964a4a0524e4c831441882c518828c2),(357,p 0x1964a4a0524e44831439882c518828c2),(358,p 0xa52818c6)] ?_
  decide +kernel

theorem step111576 : Forces 13 101 11 [1,5,0,0,4,10,2,7,0,0,8,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step111577 : Forces 13 101 11 [1,5,0,0,4,0,2,7,10,0,8,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step267002 : Forces 13 101 13 [1,5,0,0,4,0,2,7,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267003 : Forces 13 101 13 [1,5,12,0,4,0,2,7,0,10,8,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step267004 : Forces 13 101 13 [1,5,0,12,4,0,2,7,0,10,8,3] [] Required := by
  refine priced 10000 [(430,p 0x64b4a05a4e4c831441882c518828c2),(645,p 0x64a4a0524e44831439882c518828c2),(108,p 0x252922398a1c318818c2)] ?_
  decide +kernel

theorem step267005 : Forces 13 101 13 [1,5,0,0,4,12,2,7,0,10,8,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step267006 : Forces 13 101 13 [1,5,0,0,4,0,2,7,12,10,8,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step179068 : Forces 13 101 12 [1,5,0,0,4,0,2,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step267002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267003⟩, step267004⟩, True.intro⟩, step267005⟩, True.intro⟩, True.intro⟩, step267006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111578 : Forces 13 101 11 [1,5,0,0,4,0,2,7,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step179068
  decide +kernel

theorem step59150 : Forces 13 101 10 [1,5,0,0,4,0,2,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step111573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111574⟩, step111575⟩, True.intro⟩, step111576⟩, True.intro⟩, True.intro⟩, step111577⟩, step111578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27402 : Forces 13 101 9 [1,5,0,0,4,0,2,7,0,0,8,3] [] Required := by
  refine advance 6 8 ?_ step59150
  decide +kernel

theorem step12512 : Forces 13 101 8 [1,5,0,0,4,0,2,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step27396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27397⟩, step27398⟩, True.intro⟩, step27399⟩, True.intro⟩, True.intro⟩, step27400⟩, step27401⟩, step27402⟩, True.intro⟩
  decide +kernel

theorem step27403 : Forces 13 101 9 [1,5,0,0,4,0,2,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59151 : Forces 13 101 10 [1,5,8,0,4,0,2,0,7,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59152 : Forces 13 101 10 [1,5,8,9,4,0,2,0,7,0,0,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step59153 : Forces 13 101 10 [1,5,8,0,4,9,2,0,7,0,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step59154 : Forces 13 101 10 [1,5,8,0,4,0,2,9,7,0,0,3] [] Required := by
  refine priced 10003 [(351,p 0x32c98a48c520628e4c931478a41852082902),(351,p 0x32c98a48a520528e4c931478a41852082902),(351,p 0x32c98a48a520528e4c831458a41852082902),(175,p 0x3252943c63142108)] ?_
  decide +kernel

theorem step59155 : Forces 13 101 10 [1,5,8,0,4,0,2,0,7,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e44831478a41852082902),(2,p 0xc98b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step111579 : Forces 13 101 11 [1,5,8,0,4,0,2,0,7,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111580 : Forces 13 101 11 [1,5,8,10,4,0,2,0,7,0,9,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step111581 : Forces 13 101 11 [1,5,8,0,4,10,2,0,7,0,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111582 : Forces 13 101 11 [1,5,8,0,4,0,2,10,7,0,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step179069 : Forces 13 101 12 [1,5,8,0,4,0,2,0,7,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step179070 : Forces 13 101 12 [1,5,8,11,4,0,2,0,7,10,9,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step179071 : Forces 13 101 12 [1,5,8,0,4,11,2,0,7,10,9,3] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step179072 : Forces 13 101 12 [1,5,8,0,4,0,2,11,7,10,9,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step111583 : Forces 13 101 11 [1,5,8,0,4,0,2,0,7,10,9,3] [] Required := by
  refine splitGap ?_ step179069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179070⟩, True.intro⟩, step179071⟩, True.intro⟩, step179072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59156 : Forces 13 101 10 [1,5,8,0,4,0,2,0,7,0,9,3] [] Required := by
  refine splitGap ?_ step111579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111580⟩, True.intro⟩, step111581⟩, True.intro⟩, step111582⟩, True.intro⟩, step111583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27404 : Forces 13 101 9 [1,5,8,0,4,0,2,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step59151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59152⟩, True.intro⟩, step59153⟩, True.intro⟩, step59154⟩, True.intro⟩, step59155⟩, step59156⟩, True.intro⟩
  decide +kernel

theorem step27405 : Forces 13 101 9 [1,5,0,8,4,0,2,0,7,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step27406 : Forces 13 101 9 [1,5,0,0,4,8,2,0,7,0,0,3] [] Required := by
  refine priced 10007 [(556,p 0x659314932620e29061282913c718838c2),(555,p 0x195ca52489083891c318818c2),(1111,p 0x2e5294),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step27407 : Forces 13 101 9 [1,5,0,0,4,0,2,8,7,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step59157 : Forces 13 101 10 [1,5,0,0,4,0,2,0,7,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59158 : Forces 13 101 10 [1,5,9,0,4,0,2,0,7,8,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step59159 : Forces 13 101 10 [1,5,0,9,4,0,2,0,7,8,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e4c831439882c518828c2),(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59160 : Forces 13 101 10 [1,5,0,0,4,9,2,0,7,8,0,3] [] Required := by
  refine collision 4 7 8 10 15 ?_
  decide +kernel

theorem step59161 : Forces 13 101 10 [1,5,0,0,4,0,2,9,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step111584 : Forces 13 101 11 [1,5,0,0,4,0,2,0,7,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111585 : Forces 13 101 11 [1,5,10,0,4,0,2,0,7,8,9,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step111586 : Forces 13 101 11 [1,5,0,10,4,0,2,0,7,8,9,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step111587 : Forces 13 101 11 [1,5,0,0,4,10,2,0,7,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111588 : Forces 13 101 11 [1,5,0,0,4,0,2,10,7,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step59162 : Forces 13 101 10 [1,5,0,0,4,0,2,0,7,8,9,3] [] Required := by
  refine splitGap ?_ step111584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111585⟩, step111586⟩, True.intro⟩, step111587⟩, True.intro⟩, step111588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27408 : Forces 13 101 9 [1,5,0,0,4,0,2,0,7,8,0,3] [] Required := by
  refine splitGap ?_ step59157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59158⟩, step59159⟩, True.intro⟩, step59160⟩, True.intro⟩, step59161⟩, True.intro⟩, True.intro⟩, step59162⟩, True.intro⟩
  decide +kernel

theorem step59163 : Forces 13 101 10 [1,5,0,0,4,0,2,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111589 : Forces 13 101 11 [1,5,9,0,4,0,2,0,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111590 : Forces 13 101 11 [1,5,9,10,4,0,2,0,7,0,8,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step111591 : Forces 13 101 11 [1,5,9,0,4,10,2,0,7,0,8,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111592 : Forces 13 101 11 [1,5,9,0,4,0,2,10,7,0,8,3] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e4c931478a41852082902),(667,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step111593 : Forces 13 101 11 [1,5,9,0,4,0,2,0,7,10,8,3] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step59164 : Forces 13 101 10 [1,5,9,0,4,0,2,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step111589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111590⟩, True.intro⟩, step111591⟩, True.intro⟩, step111592⟩, True.intro⟩, step111593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59165 : Forces 13 101 10 [1,5,0,9,4,0,2,0,7,0,8,3] [] Required := by
  refine priced 9996 [(121,p 0x19314932620e64a31449883c718838c2),(303,p 0x1931492e5a0e4c831439882c518828c2),(606,p 0x1931492a520e44731439882c518828c2),(182,p 0xa528398c)] ?_
  decide +kernel

theorem step59166 : Forces 13 101 10 [1,5,0,0,4,9,2,0,7,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59167 : Forces 13 101 10 [1,5,0,0,4,0,2,9,7,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111594 : Forces 13 101 11 [1,5,0,0,4,0,2,0,7,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111595 : Forces 13 101 11 [1,5,10,0,4,0,2,0,7,9,8,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step111596 : Forces 13 101 11 [1,5,0,10,4,0,2,0,7,9,8,3] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step111597 : Forces 13 101 11 [1,5,0,0,4,10,2,0,7,9,8,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step111598 : Forces 13 101 11 [1,5,0,0,4,0,2,10,7,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step59168 : Forces 13 101 10 [1,5,0,0,4,0,2,0,7,9,8,3] [] Required := by
  refine splitGap ?_ step111594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111595⟩, step111596⟩, True.intro⟩, step111597⟩, True.intro⟩, step111598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27409 : Forces 13 101 9 [1,5,0,0,4,0,2,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step59163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59164⟩, step59165⟩, True.intro⟩, step59166⟩, True.intro⟩, step59167⟩, True.intro⟩, step59168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12513 : Forces 13 101 8 [1,5,0,0,4,0,2,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step27403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27404⟩, step27405⟩, True.intro⟩, step27406⟩, True.intro⟩, step27407⟩, True.intro⟩, step27408⟩, step27409⟩, True.intro⟩
  decide +kernel

theorem step27410 : Forces 13 101 9 [1,5,0,0,4,0,2,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59169 : Forces 13 101 10 [1,5,8,0,4,0,2,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step59170 : Forces 13 101 10 [1,5,8,9,4,0,2,0,0,7,0,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step59171 : Forces 13 101 10 [1,5,8,0,4,9,2,0,0,7,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step111599 : Forces 13 101 11 [1,5,8,0,4,0,2,9,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step111600 : Forces 13 101 11 [1,5,8,10,4,0,2,9,0,7,0,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step111601 : Forces 13 101 11 [1,5,8,0,4,10,2,9,0,7,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111602 : Forces 13 101 11 [1,5,8,0,4,0,2,9,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step111603 : Forces 13 101 11 [1,5,8,0,4,0,2,9,0,7,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step59172 : Forces 13 101 10 [1,5,8,0,4,0,2,9,0,7,0,3] [] Required := by
  refine splitGap ?_ step111599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111600⟩, True.intro⟩, step111601⟩, True.intro⟩, True.intro⟩, step111602⟩, True.intro⟩, step111603⟩, True.intro⟩
  decide +kernel

theorem step59173 : Forces 13 101 10 [1,5,8,0,4,0,2,0,9,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e44831478a41852082902),(2,p 0xc98b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step111604 : Forces 13 101 11 [1,5,8,0,4,0,2,0,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step111605 : Forces 13 101 11 [1,5,8,10,4,0,2,0,0,7,9,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step111606 : Forces 13 101 11 [1,5,8,0,4,10,2,0,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111607 : Forces 13 101 11 [1,5,8,0,4,0,2,10,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step111608 : Forces 13 101 11 [1,5,8,0,4,0,2,0,10,7,9,3] [] Required := by
  refine priced 10001 [(769,p 0x2a520e44731458a41852082902),(769,p 0x992838f1cc5162106),(770,p 0x22420e3c73142908)] ?_
  decide +kernel

theorem step59174 : Forces 13 101 10 [1,5,8,0,4,0,2,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step111604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111605⟩, True.intro⟩, step111606⟩, True.intro⟩, step111607⟩, step111608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27411 : Forces 13 101 9 [1,5,8,0,4,0,2,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step59169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59170⟩, True.intro⟩, step59171⟩, True.intro⟩, step59172⟩, step59173⟩, True.intro⟩, step59174⟩, True.intro⟩
  decide +kernel

theorem step27412 : Forces 13 101 9 [1,5,0,8,4,0,2,0,0,7,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27413 : Forces 13 101 9 [1,5,0,0,4,8,2,0,0,7,0,3] [] Required := by
  refine priced 9999 [(265,p 0x64c5a8cb2620e31061482913c718838c2),(158,p 0x64c5a8cb2620e29061282913c718838c2),(1217,p 0x19316a2a890838b1c318818c2),(371,p 0xb5ac2108)] ?_
  decide +kernel

theorem step59175 : Forces 13 101 10 [1,5,0,0,4,0,2,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step59176 : Forces 13 101 10 [1,5,9,0,4,0,2,8,0,7,0,3] [] Required := by
  refine priced 40 [(3,p 0x3262d464a4a0524e44831478a41852082902),(1,p 0x3262d464a4a0524e44831458a41842082102),(2,p 0x3262d45494a04a4e4473142908),(8,p 0x5ad6)] ?_
  decide +kernel

theorem step59177 : Forces 13 101 10 [1,5,0,9,4,0,2,8,0,7,0,3] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0624e54931441882c518828c2),(833,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59178 : Forces 13 101 10 [1,5,0,0,4,9,2,8,0,7,0,3] [] Required := by
  refine priced 9999 [(1176,p 0x19316a2e5250292712930f2c418820c2),(589,p 0x192d6a1294891c318818c2)] ?_
  decide +kernel

theorem step59179 : Forces 13 101 10 [1,5,0,0,4,0,2,8,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step179073 : Forces 13 101 12 [1,5,0,0,4,0,2,8,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step179074 : Forces 13 101 12 [1,5,11,0,4,0,2,8,0,7,9,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step179075 : Forces 13 101 12 [1,5,0,11,4,0,2,8,0,7,9,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step179076 : Forces 13 101 12 [1,5,0,0,4,11,2,8,0,7,9,3] [] Required := by
  refine priced 3 [(1,p 0x13252812938b1c318818c2)] ?_
  decide +kernel

theorem step179077 : Forces 13 101 12 [1,5,0,0,4,0,2,8,11,7,9,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111609 : Forces 13 101 11 [1,5,0,0,4,0,2,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step179073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179074⟩, step179075⟩, True.intro⟩, step179076⟩, True.intro⟩, True.intro⟩, step179077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59180 : Forces 13 101 10 [1,5,0,0,4,0,2,8,0,7,9,3] [] Required := by
  refine advance 6 8 ?_ step111609
  decide +kernel

theorem step27414 : Forces 13 101 9 [1,5,0,0,4,0,2,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step59175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59176⟩, step59177⟩, True.intro⟩, step59178⟩, True.intro⟩, True.intro⟩, step59179⟩, True.intro⟩, step59180⟩, True.intro⟩
  decide +kernel

theorem step59181 : Forces 13 101 10 [1,5,0,0,4,0,2,0,8,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59182 : Forces 13 101 10 [1,5,9,0,4,0,2,0,8,7,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step59183 : Forces 13 101 10 [1,5,0,9,4,0,2,0,8,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e4c831439882c518828c2),(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59184 : Forces 13 101 10 [1,5,0,0,4,9,2,0,8,7,0,3] [] Required := by
  refine collision 4 7 8 10 15 ?_
  decide +kernel

theorem step59185 : Forces 13 101 10 [1,5,0,0,4,0,2,9,8,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step111610 : Forces 13 101 11 [1,5,0,0,4,0,2,0,8,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111611 : Forces 13 101 11 [1,5,10,0,4,0,2,0,8,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111612 : Forces 13 101 11 [1,5,0,10,4,0,2,0,8,7,9,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step111613 : Forces 13 101 11 [1,5,0,0,4,10,2,0,8,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111614 : Forces 13 101 11 [1,5,0,0,4,0,2,10,8,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step59186 : Forces 13 101 10 [1,5,0,0,4,0,2,0,8,7,9,3] [] Required := by
  refine splitGap ?_ step111610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111611⟩, step111612⟩, True.intro⟩, step111613⟩, True.intro⟩, step111614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27415 : Forces 13 101 9 [1,5,0,0,4,0,2,0,8,7,0,3] [] Required := by
  refine splitGap ?_ step59181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59182⟩, step59183⟩, True.intro⟩, step59184⟩, True.intro⟩, step59185⟩, True.intro⟩, True.intro⟩, step59186⟩, True.intro⟩
  decide +kernel

theorem step59187 : Forces 13 101 10 [1,5,0,0,4,0,2,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59188 : Forces 13 101 10 [1,5,9,0,4,0,2,0,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step59189 : Forces 13 101 10 [1,5,0,9,4,0,2,0,0,7,8,3] [] Required := by
  refine priced 16 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step59190 : Forces 13 101 10 [1,5,0,0,4,9,2,0,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59191 : Forces 13 101 10 [1,5,0,0,4,0,2,9,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111615 : Forces 13 101 11 [1,5,0,0,4,0,2,0,9,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111616 : Forces 13 101 11 [1,5,10,0,4,0,2,0,9,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step111617 : Forces 13 101 11 [1,5,0,10,4,0,2,0,9,7,8,3] [] Required := by
  refine priced 10002 [(109,p 0x32620e54931441882c518828c2),(978,p 0x2a520e44831439882c518828c2),(217,p 0x22420e3c731418c6)] ?_
  decide +kernel

theorem step111618 : Forces 13 101 11 [1,5,0,0,4,10,2,0,9,7,8,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step111619 : Forces 13 101 11 [1,5,0,0,4,0,2,10,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step59192 : Forces 13 101 10 [1,5,0,0,4,0,2,0,9,7,8,3] [] Required := by
  refine splitGap ?_ step111615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111616⟩, step111617⟩, True.intro⟩, step111618⟩, True.intro⟩, step111619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27416 : Forces 13 101 9 [1,5,0,0,4,0,2,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step59187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59188⟩, step59189⟩, True.intro⟩, step59190⟩, True.intro⟩, step59191⟩, step59192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12514 : Forces 13 101 8 [1,5,0,0,4,0,2,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step27410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27411⟩, step27412⟩, True.intro⟩, step27413⟩, True.intro⟩, step27414⟩, step27415⟩, True.intro⟩, step27416⟩, True.intro⟩
  decide +kernel

end Pure13L101
