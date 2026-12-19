import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16906 : Forces 13 101 8 [1,4,6,0,0,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a278a41852082902),(1,p 0x196594c941c89e68841842082102),(1,p 0x196534c841c79a2908)] ?_
  decide +kernel

theorem step16907 : Forces 13 101 8 [1,4,6,7,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step37663 : Forces 13 101 9 [1,4,6,0,7,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step37664 : Forces 13 101 9 [1,4,6,8,7,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step37665 : Forces 13 101 9 [1,4,6,0,7,8,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step37666 : Forces 13 101 9 [1,4,6,0,7,0,3,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step79232 : Forces 13 101 10 [1,4,6,0,7,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79233 : Forces 13 101 10 [1,4,6,9,7,0,3,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79234 : Forces 13 101 10 [1,4,6,0,7,9,3,0,8,0,0,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98a499290714830941478e41872083902),(416,p 0x1954a52499083884182108),(2917,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step79235 : Forces 13 101 10 [1,4,6,0,7,0,3,9,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step309818 : Forces 13 101 13 [1,4,6,0,7,0,3,0,8,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step309819 : Forces 13 101 13 [1,4,6,12,7,0,3,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step381505 : Forces 13 101 14 [1,4,6,0,7,12,3,0,8,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step381506 : Forces 13 101 14 [1,4,6,13,7,12,3,0,8,9,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step381507 : Forces 13 101 14 [1,4,6,0,7,12,3,13,8,9,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a458a41842082102)] ?_
  decide +kernel

theorem step381508 : Forces 13 101 14 [1,4,6,0,7,12,3,0,8,9,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step309820 : Forces 13 101 13 [1,4,6,0,7,12,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step381505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381507⟩, True.intro⟩, True.intro⟩, step381508⟩, True.intro⟩
  decide +kernel

theorem step309821 : Forces 13 101 13 [1,4,6,0,7,0,3,12,8,9,0,2] [] Required := by
  refine priced 9998 [(385,p 0x64c5a862d24c831458a41852082902),(769,p 0x64c5a862d24c831458a41842082102),(384,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step381509 : Forces 13 101 14 [1,4,6,0,7,0,3,0,8,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step381510 : Forces 13 101 14 [1,4,6,13,7,0,3,0,8,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step381511 : Forces 13 101 14 [1,4,6,0,7,13,3,0,8,9,12,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step381512 : Forces 13 101 14 [1,4,6,0,7,0,3,13,8,9,12,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step309822 : Forces 13 101 13 [1,4,6,0,7,0,3,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step381509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381510⟩, True.intro⟩, step381511⟩, True.intro⟩, step381512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216924 : Forces 13 101 12 [1,4,6,0,7,0,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step309818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309819⟩, True.intro⟩, step309820⟩, True.intro⟩, step309821⟩, True.intro⟩, True.intro⟩, step309822⟩, True.intro⟩
  decide +kernel

theorem step139652 : Forces 13 101 11 [1,4,6,0,7,0,3,0,8,9,0,2] [] Required := by
  refine advance 0 3 ?_ step216924
  decide +kernel

theorem step79236 : Forces 13 101 10 [1,4,6,0,7,0,3,0,8,9,0,2] [] Required := by
  refine advance 1 3 ?_ step139652
  decide +kernel

theorem step79237 : Forces 13 101 10 [1,4,6,0,7,0,3,0,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37667 : Forces 13 101 9 [1,4,6,0,7,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step79232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79233⟩, True.intro⟩, step79234⟩, True.intro⟩, step79235⟩, True.intro⟩, step79236⟩, step79237⟩, True.intro⟩
  decide +kernel

theorem step79238 : Forces 13 101 10 [1,4,6,0,7,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79239 : Forces 13 101 10 [1,4,6,9,7,0,3,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79240 : Forces 13 101 10 [1,4,6,0,7,9,3,0,0,8,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step79241 : Forces 13 101 10 [1,4,6,0,7,0,3,9,0,8,0,2] [] Required := by
  refine priced 20 [(2,p 0x3262d464a4a0524e44831468a41852082902),(2,p 0x316b1294873182108),(1,p 0x18b5894a4398c),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step309823 : Forces 13 101 13 [1,4,6,0,7,0,3,0,9,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step309824 : Forces 13 101 13 [1,4,6,12,7,0,3,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step381513 : Forces 13 101 14 [1,4,6,0,7,12,3,0,9,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step381514 : Forces 13 101 14 [1,4,6,13,7,12,3,0,9,8,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step381515 : Forces 13 101 14 [1,4,6,0,7,12,3,13,9,8,0,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step381516 : Forces 13 101 14 [1,4,6,0,7,12,3,0,9,8,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step309825 : Forces 13 101 13 [1,4,6,0,7,12,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step381513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381515⟩, True.intro⟩, True.intro⟩, step381516⟩, True.intro⟩
  decide +kernel

theorem step309826 : Forces 13 101 13 [1,4,6,0,7,0,3,12,9,8,0,2] [] Required := by
  refine priced 9998 [(385,p 0x64c5a862d24c831458a41852082902),(769,p 0x64c5a862d24c831458a41842082102),(384,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step381517 : Forces 13 101 14 [1,4,6,0,7,0,3,0,9,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step381518 : Forces 13 101 14 [1,4,6,13,7,0,3,0,9,8,12,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step381519 : Forces 13 101 14 [1,4,6,0,7,13,3,0,9,8,12,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step381520 : Forces 13 101 14 [1,4,6,0,7,0,3,13,9,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step309827 : Forces 13 101 13 [1,4,6,0,7,0,3,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step381517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381518⟩, True.intro⟩, step381519⟩, True.intro⟩, step381520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216925 : Forces 13 101 12 [1,4,6,0,7,0,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step309823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309824⟩, True.intro⟩, step309825⟩, True.intro⟩, step309826⟩, True.intro⟩, True.intro⟩, step309827⟩, True.intro⟩
  decide +kernel

theorem step139653 : Forces 13 101 11 [1,4,6,0,7,0,3,0,9,8,0,2] [] Required := by
  refine advance 0 3 ?_ step216925
  decide +kernel

theorem step79242 : Forces 13 101 10 [1,4,6,0,7,0,3,0,9,8,0,2] [] Required := by
  refine advance 1 3 ?_ step139653
  decide +kernel

theorem step79243 : Forces 13 101 10 [1,4,6,0,7,0,3,0,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37668 : Forces 13 101 9 [1,4,6,0,7,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79239⟩, True.intro⟩, step79240⟩, True.intro⟩, step79241⟩, step79242⟩, True.intro⟩, step79243⟩, True.intro⟩
  decide +kernel

theorem step37669 : Forces 13 101 9 [1,4,6,0,7,0,3,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16908 : Forces 13 101 8 [1,4,6,0,7,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37664⟩, True.intro⟩, step37665⟩, True.intro⟩, step37666⟩, step37667⟩, step37668⟩, step37669⟩, True.intro⟩
  decide +kernel

theorem step16909 : Forces 13 101 8 [1,4,6,0,0,7,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step16910 : Forces 13 101 8 [1,4,6,0,0,0,3,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step37670 : Forces 13 101 9 [1,4,6,0,0,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step37671 : Forces 13 101 9 [1,4,6,8,0,0,3,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step79244 : Forces 13 101 10 [1,4,6,0,8,0,3,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79245 : Forces 13 101 10 [1,4,6,9,8,0,3,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79246 : Forces 13 101 10 [1,4,6,0,8,9,3,0,7,0,0,2] [] Required := by
  refine priced 10000 [(789,p 0x32c98a495290712830841478c41852082902),(264,p 0x1964a524992838841858841842082102),(526,p 0x655294926420e),(1579,p 0x325294)] ?_
  decide +kernel

theorem step79247 : Forces 13 101 10 [1,4,6,0,8,0,3,9,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step309828 : Forces 13 101 13 [1,4,6,0,8,0,3,0,7,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step309829 : Forces 13 101 13 [1,4,6,12,8,0,3,0,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step381521 : Forces 13 101 14 [1,4,6,0,8,12,3,0,7,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step381522 : Forces 13 101 14 [1,4,6,13,8,12,3,0,7,9,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step381523 : Forces 13 101 14 [1,4,6,0,8,12,3,13,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step381524 : Forces 13 101 14 [1,4,6,0,8,12,3,0,7,9,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step309830 : Forces 13 101 13 [1,4,6,0,8,12,3,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step381521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381523⟩, True.intro⟩, True.intro⟩, step381524⟩, True.intro⟩
  decide +kernel

theorem step309831 : Forces 13 101 13 [1,4,6,0,8,0,3,12,7,9,0,2] [] Required := by
  refine priced 9998 [(385,p 0x64c5a862d24c831458a41852082902),(769,p 0x64c5a862d24c831458a41842082102),(384,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step381525 : Forces 13 101 14 [1,4,6,0,8,0,3,0,7,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step381526 : Forces 13 101 14 [1,4,6,13,8,0,3,0,7,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step381527 : Forces 13 101 14 [1,4,6,0,8,13,3,0,7,9,12,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step381528 : Forces 13 101 14 [1,4,6,0,8,0,3,13,7,9,12,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step309832 : Forces 13 101 13 [1,4,6,0,8,0,3,0,7,9,12,2] [] Required := by
  refine splitGap ?_ step381525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381526⟩, True.intro⟩, step381527⟩, True.intro⟩, step381528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216926 : Forces 13 101 12 [1,4,6,0,8,0,3,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step309828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309829⟩, True.intro⟩, step309830⟩, True.intro⟩, step309831⟩, True.intro⟩, True.intro⟩, step309832⟩, True.intro⟩
  decide +kernel

theorem step139654 : Forces 13 101 11 [1,4,6,0,8,0,3,0,7,9,0,2] [] Required := by
  refine advance 0 3 ?_ step216926
  decide +kernel

theorem step79248 : Forces 13 101 10 [1,4,6,0,8,0,3,0,7,9,0,2] [] Required := by
  refine advance 1 3 ?_ step139654
  decide +kernel

theorem step79249 : Forces 13 101 10 [1,4,6,0,8,0,3,0,7,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37672 : Forces 13 101 9 [1,4,6,0,8,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step79244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79245⟩, True.intro⟩, step79246⟩, True.intro⟩, step79247⟩, True.intro⟩, step79248⟩, step79249⟩, True.intro⟩
  decide +kernel

theorem step37673 : Forces 13 101 9 [1,4,6,0,0,8,3,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step37674 : Forces 13 101 9 [1,4,6,0,0,0,3,8,7,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step37675 : Forces 13 101 9 [1,4,6,0,0,0,3,0,7,8,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step37676 : Forces 13 101 9 [1,4,6,0,0,0,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16911 : Forces 13 101 8 [1,4,6,0,0,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step37670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37671⟩, step37672⟩, step37673⟩, True.intro⟩, step37674⟩, True.intro⟩, step37675⟩, step37676⟩, True.intro⟩
  decide +kernel

theorem step37677 : Forces 13 101 9 [1,4,6,0,0,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step37678 : Forces 13 101 9 [1,4,6,8,0,0,3,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step79250 : Forces 13 101 10 [1,4,6,0,8,0,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79251 : Forces 13 101 10 [1,4,6,9,8,0,3,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79252 : Forces 13 101 10 [1,4,6,0,8,9,3,0,0,7,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step79253 : Forces 13 101 10 [1,4,6,0,8,0,3,9,0,7,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d454a4a04a4e44731458a41842082102),(1666,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step309833 : Forces 13 101 13 [1,4,6,0,8,0,3,0,9,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step309834 : Forces 13 101 13 [1,4,6,12,8,0,3,0,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step381529 : Forces 13 101 14 [1,4,6,0,8,12,3,0,9,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step381530 : Forces 13 101 14 [1,4,6,13,8,12,3,0,9,7,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step381531 : Forces 13 101 14 [1,4,6,0,8,12,3,13,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step381532 : Forces 13 101 14 [1,4,6,0,8,12,3,0,9,7,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step309835 : Forces 13 101 13 [1,4,6,0,8,12,3,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step381529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381531⟩, True.intro⟩, True.intro⟩, step381532⟩, True.intro⟩
  decide +kernel

theorem step309836 : Forces 13 101 13 [1,4,6,0,8,0,3,12,9,7,0,2] [] Required := by
  refine priced 9998 [(385,p 0x64c5a862d24c831458a41852082902),(769,p 0x64c5a862d24c831458a41842082102),(384,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step381533 : Forces 13 101 14 [1,4,6,0,8,0,3,0,9,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step381534 : Forces 13 101 14 [1,4,6,13,8,0,3,0,9,7,12,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step381535 : Forces 13 101 14 [1,4,6,0,8,13,3,0,9,7,12,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step381536 : Forces 13 101 14 [1,4,6,0,8,0,3,13,9,7,12,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step309837 : Forces 13 101 13 [1,4,6,0,8,0,3,0,9,7,12,2] [] Required := by
  refine splitGap ?_ step381533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381534⟩, True.intro⟩, step381535⟩, True.intro⟩, step381536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216927 : Forces 13 101 12 [1,4,6,0,8,0,3,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step309833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309834⟩, True.intro⟩, step309835⟩, True.intro⟩, step309836⟩, True.intro⟩, True.intro⟩, step309837⟩, True.intro⟩
  decide +kernel

theorem step139655 : Forces 13 101 11 [1,4,6,0,8,0,3,0,9,7,0,2] [] Required := by
  refine advance 0 3 ?_ step216927
  decide +kernel

theorem step79254 : Forces 13 101 10 [1,4,6,0,8,0,3,0,9,7,0,2] [] Required := by
  refine advance 1 3 ?_ step139655
  decide +kernel

theorem step79255 : Forces 13 101 10 [1,4,6,0,8,0,3,0,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37679 : Forces 13 101 9 [1,4,6,0,8,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79251⟩, True.intro⟩, step79252⟩, True.intro⟩, step79253⟩, step79254⟩, True.intro⟩, step79255⟩, True.intro⟩
  decide +kernel

theorem step37680 : Forces 13 101 9 [1,4,6,0,0,8,3,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step37681 : Forces 13 101 9 [1,4,6,0,0,0,3,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step37682 : Forces 13 101 9 [1,4,6,0,0,0,3,0,8,7,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step37683 : Forces 13 101 9 [1,4,6,0,0,0,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16912 : Forces 13 101 8 [1,4,6,0,0,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step37677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37678⟩, step37679⟩, step37680⟩, True.intro⟩, step37681⟩, step37682⟩, True.intro⟩, step37683⟩, True.intro⟩
  decide +kernel

theorem step16913 : Forces 13 101 8 [1,4,6,0,0,0,3,0,0,0,7,2] [] Required := by
  refine priced 10001 [(455,p 0x6594c941c89e58a41852082902),(454,p 0x6594c941c89e58a41842082102),(1818,p 0x55344841c7962108),(1818,p 0x154c84206962108),(910,p 0x5494a4294a)] ?_
  decide +kernel

theorem step7809 : Forces 13 101 7 [1,4,6,0,0,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step16906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16907⟩, step16908⟩, step16909⟩, True.intro⟩, step16910⟩, step16911⟩, step16912⟩, step16913⟩, True.intro⟩
  decide +kernel

theorem step16914 : Forces 13 101 8 [1,4,0,6,0,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step16915 : Forces 13 101 8 [1,4,7,6,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step37684 : Forces 13 101 9 [1,4,0,6,7,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37685 : Forces 13 101 9 [1,4,8,6,7,0,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step37686 : Forces 13 101 9 [1,4,0,6,7,8,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step37687 : Forces 13 101 9 [1,4,0,6,7,0,3,8,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964a4a0524e44831441882c518828c2),(1,p 0xcaa4a52)] ?_
  decide +kernel

theorem step79256 : Forces 13 101 10 [1,4,0,6,7,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79257 : Forces 13 101 10 [1,4,9,6,7,0,3,0,8,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step79258 : Forces 13 101 10 [1,4,0,6,7,9,3,0,8,0,0,2] [] Required := by
  refine priced 10004 [(50,p 0x32c98a499310718830a414520844718838c2),(148,p 0x32c98a499310718830a41452083c718838c2),(50,p 0x32c98a49529071283094144a083c718838c2),(1039,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79259 : Forces 13 101 10 [1,4,0,6,7,0,3,9,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831439882c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step79260 : Forces 13 101 10 [1,4,0,6,7,0,3,0,8,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step139656 : Forces 13 101 11 [1,4,0,6,7,0,3,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139657 : Forces 13 101 11 [1,4,10,6,7,0,3,0,8,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step139658 : Forces 13 101 11 [1,4,0,6,7,10,3,0,8,0,9,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step139659 : Forces 13 101 11 [1,4,0,6,7,0,3,10,8,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step309838 : Forces 13 101 13 [1,4,0,6,7,0,3,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309839 : Forces 13 101 13 [1,4,12,6,7,0,3,0,8,10,9,2] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step309840 : Forces 13 101 13 [1,4,0,6,7,12,3,0,8,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step309841 : Forces 13 101 13 [1,4,0,6,7,0,3,12,8,10,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step216928 : Forces 13 101 12 [1,4,0,6,7,0,3,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step309838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309839⟩, True.intro⟩, True.intro⟩, step309840⟩, True.intro⟩, step309841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139660 : Forces 13 101 11 [1,4,0,6,7,0,3,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step216928
  decide +kernel

theorem step79261 : Forces 13 101 10 [1,4,0,6,7,0,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step139656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139657⟩, True.intro⟩, True.intro⟩, step139658⟩, True.intro⟩, step139659⟩, True.intro⟩, step139660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37688 : Forces 13 101 9 [1,4,0,6,7,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step79256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79257⟩, True.intro⟩, True.intro⟩, step79258⟩, True.intro⟩, step79259⟩, True.intro⟩, step79260⟩, step79261⟩, True.intro⟩
  decide +kernel

theorem step79262 : Forces 13 101 10 [1,4,0,6,7,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79263 : Forces 13 101 10 [1,4,9,6,7,0,3,0,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step79264 : Forces 13 101 10 [1,4,0,6,7,9,3,0,0,8,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d465931071483094144a083c718838c2),(1,p 0x19316a329928388418420a2c418820c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step79265 : Forces 13 101 10 [1,4,0,6,7,0,3,9,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(926,p 0x3262d464a4a0524e44831439882c518828c2),(370,p 0x18b5894a4398c)] ?_
  decide +kernel

theorem step79266 : Forces 13 101 10 [1,4,0,6,7,0,3,0,9,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step139661 : Forces 13 101 11 [1,4,0,6,7,0,3,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139662 : Forces 13 101 11 [1,4,10,6,7,0,3,0,0,8,9,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step139663 : Forces 13 101 11 [1,4,0,6,7,10,3,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step139664 : Forces 13 101 11 [1,4,0,6,7,0,3,10,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step309842 : Forces 13 101 13 [1,4,0,6,7,0,3,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309843 : Forces 13 101 13 [1,4,12,6,7,0,3,0,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309844 : Forces 13 101 13 [1,4,0,6,7,12,3,0,10,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step309845 : Forces 13 101 13 [1,4,0,6,7,0,3,12,10,8,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step216929 : Forces 13 101 12 [1,4,0,6,7,0,3,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step309842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309843⟩, True.intro⟩, True.intro⟩, step309844⟩, True.intro⟩, step309845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139665 : Forces 13 101 11 [1,4,0,6,7,0,3,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step216929
  decide +kernel

theorem step79267 : Forces 13 101 10 [1,4,0,6,7,0,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step139661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139662⟩, True.intro⟩, True.intro⟩, step139663⟩, True.intro⟩, step139664⟩, step139665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37689 : Forces 13 101 9 [1,4,0,6,7,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79263⟩, True.intro⟩, True.intro⟩, step79264⟩, True.intro⟩, step79265⟩, step79266⟩, True.intro⟩, step79267⟩, True.intro⟩
  decide +kernel

theorem step79268 : Forces 13 101 10 [1,4,0,6,7,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79269 : Forces 13 101 10 [1,4,9,6,7,0,3,0,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step79270 : Forces 13 101 10 [1,4,0,6,7,9,3,0,0,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(714,p 0x2a9a2420e),(714,p 0x2a4a52)] ?_
  decide +kernel

theorem step216930 : Forces 13 101 12 [1,4,0,6,7,0,3,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step216931 : Forces 13 101 12 [1,4,11,6,7,0,3,9,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step216932 : Forces 13 101 12 [1,4,0,6,7,11,3,9,0,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0x32c94940949c4a4c34618830c2),(3334,p 0x2a4a52),(833,p 0x5294)] ?_
  decide +kernel

theorem step216933 : Forces 13 101 12 [1,4,0,6,7,0,3,9,11,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step420769 : Forces 13 101 15 [1,4,0,6,7,0,3,9,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step420770 : Forces 13 101 15 [1,4,14,6,7,0,3,9,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420771 : Forces 13 101 15 [1,4,0,6,7,14,3,9,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step439571 : Forces 13 101 16 [1,4,0,6,7,0,3,9,14,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439572 : Forces 13 101 16 [1,4,15,6,7,0,3,9,14,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step439573 : Forces 13 101 16 [1,4,0,6,7,15,3,9,14,11,8,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step420772 : Forces 13 101 15 [1,4,0,6,7,0,3,9,14,11,8,2] [] Required := by
  refine splitGap ?_ step439571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439572⟩, True.intro⟩, True.intro⟩, step439573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381537 : Forces 13 101 14 [1,4,0,6,7,0,3,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step420769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420770⟩, True.intro⟩, True.intro⟩, step420771⟩, True.intro⟩, True.intro⟩, step420772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309846 : Forces 13 101 13 [1,4,0,6,7,0,3,9,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step381537
  decide +kernel

theorem step216934 : Forces 13 101 12 [1,4,0,6,7,0,3,9,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step309846
  decide +kernel

theorem step139666 : Forces 13 101 11 [1,4,0,6,7,0,3,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step216930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216931⟩, True.intro⟩, True.intro⟩, step216932⟩, True.intro⟩, True.intro⟩, step216933⟩, step216934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79271 : Forces 13 101 10 [1,4,0,6,7,0,3,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139666
  decide +kernel

theorem step216935 : Forces 13 101 12 [1,4,0,6,7,0,3,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step216936 : Forces 13 101 12 [1,4,11,6,7,0,3,0,9,0,8,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step309847 : Forces 13 101 13 [1,4,0,6,7,11,3,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309848 : Forces 13 101 13 [1,4,12,6,7,11,3,0,9,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step309849 : Forces 13 101 13 [1,4,0,6,7,11,3,12,9,0,8,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step309850 : Forces 13 101 13 [1,4,0,6,7,11,3,0,9,12,8,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step216937 : Forces 13 101 12 [1,4,0,6,7,11,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step309847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309849⟩, True.intro⟩, step309850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216938 : Forces 13 101 12 [1,4,0,6,7,0,3,11,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step309851 : Forces 13 101 13 [1,4,0,6,7,0,3,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309852 : Forces 13 101 13 [1,4,12,6,7,0,3,0,9,11,8,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step309853 : Forces 13 101 13 [1,4,0,6,7,12,3,0,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step309854 : Forces 13 101 13 [1,4,0,6,7,0,3,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step216939 : Forces 13 101 12 [1,4,0,6,7,0,3,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step309851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309852⟩, True.intro⟩, True.intro⟩, step309853⟩, True.intro⟩, step309854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139667 : Forces 13 101 11 [1,4,0,6,7,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step216935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216936⟩, True.intro⟩, True.intro⟩, step216937⟩, True.intro⟩, step216938⟩, True.intro⟩, step216939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79272 : Forces 13 101 10 [1,4,0,6,7,0,3,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139667
  decide +kernel

theorem step216940 : Forces 13 101 12 [1,4,0,6,7,0,3,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step216941 : Forces 13 101 12 [1,4,11,6,7,0,3,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step309855 : Forces 13 101 13 [1,4,0,6,7,11,3,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step309856 : Forces 13 101 13 [1,4,12,6,7,11,3,0,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step447293 : Forces 13 101 17 [1,4,0,6,7,11,3,12,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447294 : Forces 13 101 17 [1,4,16,6,7,11,3,12,0,9,8,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step447295 : Forces 13 101 17 [1,4,0,6,7,11,3,12,16,9,8,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step439574 : Forces 13 101 16 [1,4,0,6,7,11,3,12,0,9,8,2] [] Required := by
  refine splitGap ?_ step447293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420773 : Forces 13 101 15 [1,4,0,6,7,11,3,12,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step439574
  decide +kernel

theorem step381538 : Forces 13 101 14 [1,4,0,6,7,11,3,12,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step420773
  decide +kernel

theorem step309857 : Forces 13 101 13 [1,4,0,6,7,11,3,12,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step381538
  decide +kernel

theorem step309858 : Forces 13 101 13 [1,4,0,6,7,11,3,0,12,9,8,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step216942 : Forces 13 101 12 [1,4,0,6,7,11,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step309855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309857⟩, step309858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309859 : Forces 13 101 13 [1,4,0,6,7,0,3,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step309860 : Forces 13 101 13 [1,4,12,6,7,0,3,11,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309861 : Forces 13 101 13 [1,4,0,6,7,12,3,11,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step309862 : Forces 13 101 13 [1,4,0,6,7,0,3,11,12,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step216943 : Forces 13 101 12 [1,4,0,6,7,0,3,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step309859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309860⟩, True.intro⟩, True.intro⟩, step309861⟩, True.intro⟩, True.intro⟩, step309862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309863 : Forces 13 101 13 [1,4,0,6,7,0,3,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309864 : Forces 13 101 13 [1,4,12,6,7,0,3,0,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309865 : Forces 13 101 13 [1,4,0,6,7,12,3,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step420774 : Forces 13 101 15 [1,4,0,6,7,0,3,12,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step420775 : Forces 13 101 15 [1,4,14,6,7,0,3,12,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420776 : Forces 13 101 15 [1,4,0,6,7,14,3,12,11,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step381539 : Forces 13 101 14 [1,4,0,6,7,0,3,12,11,9,8,2] [] Required := by
  refine splitGap ?_ step420774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420775⟩, True.intro⟩, True.intro⟩, step420776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309866 : Forces 13 101 13 [1,4,0,6,7,0,3,12,11,9,8,2] [] Required := by
  refine advance 3 5 ?_ step381539
  decide +kernel

theorem step216944 : Forces 13 101 12 [1,4,0,6,7,0,3,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step309863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309864⟩, True.intro⟩, True.intro⟩, step309865⟩, True.intro⟩, step309866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139668 : Forces 13 101 11 [1,4,0,6,7,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step216940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216941⟩, True.intro⟩, True.intro⟩, step216942⟩, True.intro⟩, step216943⟩, step216944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79273 : Forces 13 101 10 [1,4,0,6,7,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step139668
  decide +kernel

theorem step37690 : Forces 13 101 9 [1,4,0,6,7,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step79268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79269⟩, True.intro⟩, True.intro⟩, step79270⟩, True.intro⟩, step79271⟩, step79272⟩, step79273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16916 : Forces 13 101 8 [1,4,0,6,7,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37685⟩, True.intro⟩, True.intro⟩, step37686⟩, True.intro⟩, step37687⟩, step37688⟩, step37689⟩, step37690⟩, True.intro⟩
  decide +kernel

end Pure13L101
