import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12391 : Forces 13 101 8 [1,4,6,0,0,0,2,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a278a41852082902),(1,p 0x196594c941c89e68841842082102),(1,p 0x196534c841c79a2908)] ?_
  decide +kernel

theorem step12392 : Forces 13 101 8 [1,4,6,7,0,0,2,0,0,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step27114 : Forces 13 101 9 [1,4,6,0,7,0,2,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step27115 : Forces 13 101 9 [1,4,6,8,7,0,2,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step27116 : Forces 13 101 9 [1,4,6,0,7,8,2,0,0,0,0,3] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step27117 : Forces 13 101 9 [1,4,6,0,7,0,2,8,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step58732 : Forces 13 101 10 [1,4,6,0,7,0,2,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step58733 : Forces 13 101 10 [1,4,6,9,7,0,2,0,8,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step58734 : Forces 13 101 10 [1,4,6,0,7,9,2,0,8,0,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step58735 : Forces 13 101 10 [1,4,6,0,7,0,2,9,8,0,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step58736 : Forces 13 101 10 [1,4,6,0,7,0,2,0,8,9,0,3] [] Required := by
  refine priced 20 [(2,p 0x3262d431692a520e4c831478a41852082902),(1,p 0x62d644841c398c),(6,p 0x5ad6)] ?_
  decide +kernel

theorem step356217 : Forces 13 101 14 [1,4,6,0,7,0,2,0,8,0,9,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step356218 : Forces 13 101 14 [1,4,6,13,7,0,2,0,8,0,9,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step407455 : Forces 13 101 15 [1,4,6,0,7,13,2,0,8,0,9,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407456 : Forces 13 101 15 [1,4,6,14,7,13,2,0,8,0,9,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step407457 : Forces 13 101 15 [1,4,6,0,7,13,2,14,8,0,9,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step407458 : Forces 13 101 15 [1,4,6,0,7,13,2,0,8,14,9,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step356219 : Forces 13 101 14 [1,4,6,0,7,13,2,0,8,0,9,3] [] Required := by
  refine splitGap ?_ step407455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407457⟩, True.intro⟩, step407458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407459 : Forces 13 101 15 [1,4,6,0,7,0,2,13,8,0,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407460 : Forces 13 101 15 [1,4,6,14,7,0,2,13,8,0,9,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step407461 : Forces 13 101 15 [1,4,6,0,7,14,2,13,8,0,9,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step407462 : Forces 13 101 15 [1,4,6,0,7,0,2,13,8,14,9,3] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step356220 : Forces 13 101 14 [1,4,6,0,7,0,2,13,8,0,9,3] [] Required := by
  refine splitGap ?_ step407459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407460⟩, True.intro⟩, step407461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407463 : Forces 13 101 15 [1,4,6,0,7,0,2,0,8,13,9,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407464 : Forces 13 101 15 [1,4,6,14,7,0,2,0,8,13,9,3] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step407465 : Forces 13 101 15 [1,4,6,0,7,14,2,0,8,13,9,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step407466 : Forces 13 101 15 [1,4,6,0,7,0,2,14,8,13,9,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step356221 : Forces 13 101 14 [1,4,6,0,7,0,2,0,8,13,9,3] [] Required := by
  refine splitGap ?_ step407463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407464⟩, True.intro⟩, step407465⟩, True.intro⟩, step407466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266438 : Forces 13 101 13 [1,4,6,0,7,0,2,0,8,0,9,3] [] Required := by
  refine splitGap ?_ step356217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356218⟩, True.intro⟩, step356219⟩, True.intro⟩, step356220⟩, True.intro⟩, step356221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178469 : Forces 13 101 12 [1,4,6,0,7,0,2,0,8,0,9,3] [] Required := by
  refine advance 10 12 ?_ step266438
  decide +kernel

theorem step111159 : Forces 13 101 11 [1,4,6,0,7,0,2,0,8,0,9,3] [] Required := by
  refine advance 0 3 ?_ step178469
  decide +kernel

theorem step58737 : Forces 13 101 10 [1,4,6,0,7,0,2,0,8,0,9,3] [] Required := by
  refine advance 1 3 ?_ step111159
  decide +kernel

theorem step27118 : Forces 13 101 9 [1,4,6,0,7,0,2,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step58732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58733⟩, True.intro⟩, step58734⟩, True.intro⟩, step58735⟩, True.intro⟩, step58736⟩, step58737⟩, True.intro⟩
  decide +kernel

theorem step58738 : Forces 13 101 10 [1,4,6,0,7,0,2,0,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step58739 : Forces 13 101 10 [1,4,6,9,7,0,2,0,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step58740 : Forces 13 101 10 [1,4,6,0,7,9,2,0,0,8,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step58741 : Forces 13 101 10 [1,4,6,0,7,0,2,9,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step266439 : Forces 13 101 13 [1,4,6,0,7,0,2,0,9,8,0,3] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step266440 : Forces 13 101 13 [1,4,6,12,7,0,2,0,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step266441 : Forces 13 101 13 [1,4,6,0,7,12,2,0,9,8,0,3] [] Required := by
  refine priced 11 [(1,p 0x19316a18b495290712830841478a41852082902),(1,p 0x325ad444841c2108)] ?_
  decide +kernel

theorem step266442 : Forces 13 101 13 [1,4,6,0,7,0,2,12,9,8,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d244731458a41842082102),(1,p 0xc98b5111cc5162906)] ?_
  decide +kernel

theorem step356222 : Forces 13 101 14 [1,4,6,0,7,0,2,0,9,8,12,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step356223 : Forces 13 101 14 [1,4,6,13,7,0,2,0,9,8,12,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step356224 : Forces 13 101 14 [1,4,6,0,7,13,2,0,9,8,12,3] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step356225 : Forces 13 101 14 [1,4,6,0,7,0,2,13,9,8,12,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step266443 : Forces 13 101 13 [1,4,6,0,7,0,2,0,9,8,12,3] [] Required := by
  refine splitGap ?_ step356222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356223⟩, True.intro⟩, step356224⟩, True.intro⟩, step356225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178470 : Forces 13 101 12 [1,4,6,0,7,0,2,0,9,8,0,3] [] Required := by
  refine splitGap ?_ step266439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266440⟩, True.intro⟩, step266441⟩, True.intro⟩, step266442⟩, True.intro⟩, True.intro⟩, step266443⟩, True.intro⟩
  decide +kernel

theorem step111160 : Forces 13 101 11 [1,4,6,0,7,0,2,0,9,8,0,3] [] Required := by
  refine advance 0 3 ?_ step178470
  decide +kernel

theorem step58742 : Forces 13 101 10 [1,4,6,0,7,0,2,0,9,8,0,3] [] Required := by
  refine advance 1 3 ?_ step111160
  decide +kernel

theorem step58743 : Forces 13 101 10 [1,4,6,0,7,0,2,0,0,8,9,3] [] Required := by
  refine priced 10000 [(833,p 0xba64a0e3c731458a41842082102),(834,p 0xaa2420e1cc6162106),(1666,p 0x2a89083873182108),(834,p 0x2689083873182108)] ?_
  decide +kernel

theorem step27119 : Forces 13 101 9 [1,4,6,0,7,0,2,0,0,8,0,3] [] Required := by
  refine splitGap ?_ step58738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58739⟩, True.intro⟩, step58740⟩, True.intro⟩, step58741⟩, step58742⟩, True.intro⟩, step58743⟩, True.intro⟩
  decide +kernel

theorem step27120 : Forces 13 101 9 [1,4,6,0,7,0,2,0,0,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12393 : Forces 13 101 8 [1,4,6,0,7,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step27114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27115⟩, True.intro⟩, step27116⟩, True.intro⟩, step27117⟩, step27118⟩, step27119⟩, step27120⟩, True.intro⟩
  decide +kernel

theorem step12394 : Forces 13 101 8 [1,4,6,0,0,7,2,0,0,0,0,3] [] Required := by
  refine priced 10001 [(252,p 0xcb2caa520e25062278e41852082902),(420,p 0xcb2ba64a0e25061e58841842082102),(757,p 0xcb2aa6420e21061e58841842082102),(588,p 0x65955121071e2108),(504,p 0x6554d12107162108)] ?_
  decide +kernel

theorem step12395 : Forces 13 101 8 [1,4,6,0,0,0,2,7,0,0,0,3] [] Required := by
  refine priced 10002 [(455,p 0xcb2c94940a49c8a258a41852082902),(1060,p 0xcb2a92940949c89e58841842082102),(303,p 0x32caa4a502527227922106),(455,p 0x6554c94a06962108),(454,p 0x64a528294a)] ?_
  decide +kernel

theorem step27121 : Forces 13 101 9 [1,4,6,0,0,0,2,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step27122 : Forces 13 101 9 [1,4,6,8,0,0,2,0,7,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step58744 : Forces 13 101 10 [1,4,6,0,8,0,2,0,7,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step58745 : Forces 13 101 10 [1,4,6,9,8,0,2,0,7,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step58746 : Forces 13 101 10 [1,4,6,0,8,9,2,0,7,0,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step58747 : Forces 13 101 10 [1,4,6,0,8,0,2,9,7,0,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step58748 : Forces 13 101 10 [1,4,6,0,8,0,2,0,7,9,0,3] [] Required := by
  refine priced 10000 [(189,p 0x3262d431692a520e4c831478a41852082902),(1320,p 0x3262d431692a4a0e44731458a41842082102),(189,p 0x316b22420e3c63142108),(566,p 0xb5ac398c)] ?_
  decide +kernel

theorem step356226 : Forces 13 101 14 [1,4,6,0,8,0,2,0,7,0,9,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step356227 : Forces 13 101 14 [1,4,6,13,8,0,2,0,7,0,9,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step407467 : Forces 13 101 15 [1,4,6,0,8,13,2,0,7,0,9,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407468 : Forces 13 101 15 [1,4,6,14,8,13,2,0,7,0,9,3] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step407469 : Forces 13 101 15 [1,4,6,0,8,13,2,14,7,0,9,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step407470 : Forces 13 101 15 [1,4,6,0,8,13,2,0,7,14,9,3] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step356228 : Forces 13 101 14 [1,4,6,0,8,13,2,0,7,0,9,3] [] Required := by
  refine splitGap ?_ step407467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407469⟩, True.intro⟩, step407470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356229 : Forces 13 101 14 [1,4,6,0,8,0,2,13,7,0,9,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520528e4c831458a41852082902),(1,p 0x14a5073182108)] ?_
  decide +kernel

theorem step407471 : Forces 13 101 15 [1,4,6,0,8,0,2,0,7,13,9,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407472 : Forces 13 101 15 [1,4,6,14,8,0,2,0,7,13,9,3] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step407473 : Forces 13 101 15 [1,4,6,0,8,14,2,0,7,13,9,3] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step433620 : Forces 13 101 16 [1,4,6,0,8,0,2,14,7,13,9,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433621 : Forces 13 101 16 [1,4,6,15,8,0,2,14,7,13,9,3] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step433622 : Forces 13 101 16 [1,4,6,0,8,15,2,14,7,13,9,3] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step407474 : Forces 13 101 15 [1,4,6,0,8,0,2,14,7,13,9,3] [] Required := by
  refine splitGap ?_ step433620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433621⟩, True.intro⟩, step433622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356230 : Forces 13 101 14 [1,4,6,0,8,0,2,0,7,13,9,3] [] Required := by
  refine splitGap ?_ step407471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407472⟩, True.intro⟩, step407473⟩, True.intro⟩, step407474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266444 : Forces 13 101 13 [1,4,6,0,8,0,2,0,7,0,9,3] [] Required := by
  refine splitGap ?_ step356226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356227⟩, True.intro⟩, step356228⟩, True.intro⟩, step356229⟩, True.intro⟩, step356230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178471 : Forces 13 101 12 [1,4,6,0,8,0,2,0,7,0,9,3] [] Required := by
  refine advance 10 12 ?_ step266444
  decide +kernel

theorem step111161 : Forces 13 101 11 [1,4,6,0,8,0,2,0,7,0,9,3] [] Required := by
  refine advance 0 3 ?_ step178471
  decide +kernel

theorem step58749 : Forces 13 101 10 [1,4,6,0,8,0,2,0,7,0,9,3] [] Required := by
  refine advance 1 3 ?_ step111161
  decide +kernel

theorem step27123 : Forces 13 101 9 [1,4,6,0,8,0,2,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step58744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58745⟩, True.intro⟩, step58746⟩, True.intro⟩, step58747⟩, True.intro⟩, step58748⟩, step58749⟩, True.intro⟩
  decide +kernel

theorem step27124 : Forces 13 101 9 [1,4,6,0,0,8,2,0,7,0,0,3] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step27125 : Forces 13 101 9 [1,4,6,0,0,0,2,8,7,0,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step27126 : Forces 13 101 9 [1,4,6,0,0,0,2,0,7,8,0,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254a41c89e58a41842082102),(1428,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step27127 : Forces 13 101 9 [1,4,6,0,0,0,2,0,7,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12396 : Forces 13 101 8 [1,4,6,0,0,0,2,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step27121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27122⟩, step27123⟩, step27124⟩, True.intro⟩, step27125⟩, True.intro⟩, step27126⟩, step27127⟩, True.intro⟩
  decide +kernel

theorem step27128 : Forces 13 101 9 [1,4,6,0,0,0,2,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step27129 : Forces 13 101 9 [1,4,6,8,0,0,2,0,0,7,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step58750 : Forces 13 101 10 [1,4,6,0,8,0,2,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step58751 : Forces 13 101 10 [1,4,6,9,8,0,2,0,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step58752 : Forces 13 101 10 [1,4,6,0,8,9,2,0,0,7,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step58753 : Forces 13 101 10 [1,4,6,0,8,0,2,9,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step58754 : Forces 13 101 10 [1,4,6,0,8,0,2,0,9,7,0,3] [] Required := by
  refine priced 10000 [(189,p 0x3262d431692a520e4c831478a41852082902),(1320,p 0x3262d431692a4a0e44731458a41842082102),(189,p 0x316b22420e3c63142108),(566,p 0xb5ac398c)] ?_
  decide +kernel

theorem step58755 : Forces 13 101 10 [1,4,6,0,8,0,2,0,0,7,9,3] [] Required := by
  refine priced 10000 [(833,p 0xba64a0e3c731458a41842082102),(834,p 0xaa2420e1cc6162106),(1666,p 0x2a89083873182108),(834,p 0x2689083873182108)] ?_
  decide +kernel

theorem step27130 : Forces 13 101 9 [1,4,6,0,8,0,2,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step58750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58751⟩, True.intro⟩, step58752⟩, True.intro⟩, step58753⟩, step58754⟩, True.intro⟩, step58755⟩, True.intro⟩
  decide +kernel

theorem step27131 : Forces 13 101 9 [1,4,6,0,0,8,2,0,0,7,0,3] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step27132 : Forces 13 101 9 [1,4,6,0,0,0,2,8,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step27133 : Forces 13 101 9 [1,4,6,0,0,0,2,0,8,7,0,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254a41c89e58a41842082102),(1428,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step27134 : Forces 13 101 9 [1,4,6,0,0,0,2,0,0,7,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12397 : Forces 13 101 8 [1,4,6,0,0,0,2,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step27128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27129⟩, step27130⟩, step27131⟩, True.intro⟩, step27132⟩, step27133⟩, True.intro⟩, step27134⟩, True.intro⟩
  decide +kernel

theorem step12398 : Forces 13 101 8 [1,4,6,0,0,0,2,0,0,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step5542 : Forces 13 101 7 [1,4,6,0,0,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step12391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12392⟩, step12393⟩, step12394⟩, True.intro⟩, step12395⟩, step12396⟩, step12397⟩, step12398⟩, True.intro⟩
  decide +kernel

end Pure13L101
