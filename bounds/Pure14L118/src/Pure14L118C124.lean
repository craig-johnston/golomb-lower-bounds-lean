import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13421 : Forces 14 118 10 [1,7,6,0,0,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a278c41852082902),(2,p 0x1b6d554941c89e68841842082102),(2,p 0x1b5534c841c79a2108)] ?_
  decide +kernel

theorem step13422 : Forces 14 118 10 [1,7,6,9,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step25633 : Forces 14 118 11 [1,7,6,0,9,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step25634 : Forces 14 118 11 [1,7,6,10,9,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step25635 : Forces 14 118 11 [1,7,6,0,9,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step25636 : Forces 14 118 11 [1,7,6,0,9,0,4,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step47497 : Forces 14 118 12 [1,7,6,0,9,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47498 : Forces 14 118 12 [1,7,6,11,9,0,4,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step47499 : Forces 14 118 12 [1,7,6,0,9,11,4,0,10,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106)] ?_
  decide +kernel

theorem step85898 : Forces 14 118 13 [1,7,6,0,9,0,4,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85899 : Forces 14 118 13 [1,7,6,12,9,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step85900 : Forces 14 118 13 [1,7,6,0,9,12,4,11,10,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step85901 : Forces 14 118 13 [1,7,6,0,9,0,4,11,10,12,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x366ad444731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step85902 : Forces 14 118 13 [1,7,6,0,9,0,4,11,10,0,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47500 : Forces 14 118 12 [1,7,6,0,9,0,4,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step85898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85899⟩, True.intro⟩, step85900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85901⟩, step85902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85903 : Forces 14 118 13 [1,7,6,0,9,0,4,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85904 : Forces 14 118 13 [1,7,6,12,9,0,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step85905 : Forces 14 118 13 [1,7,6,0,9,12,4,0,10,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step85906 : Forces 14 118 13 [1,7,6,0,9,0,4,12,10,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step85907 : Forces 14 118 13 [1,7,6,0,9,0,4,0,10,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47501 : Forces 14 118 12 [1,7,6,0,9,0,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step85903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85904⟩, True.intro⟩, step85905⟩, True.intro⟩, step85906⟩, True.intro⟩, True.intro⟩, step85907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47502 : Forces 14 118 12 [1,7,6,0,9,0,4,0,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25637 : Forces 14 118 11 [1,7,6,0,9,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47498⟩, True.intro⟩, step47499⟩, True.intro⟩, step47500⟩, True.intro⟩, step47501⟩, step47502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47503 : Forces 14 118 12 [1,7,6,0,9,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47504 : Forces 14 118 12 [1,7,6,11,9,0,4,0,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step47505 : Forces 14 118 12 [1,7,6,0,9,11,4,0,0,10,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290712830841478c41852082902),(1539,p 0x18b59344841c2108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step47506 : Forces 14 118 12 [1,7,6,0,9,0,4,11,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step85908 : Forces 14 118 13 [1,7,6,0,9,0,4,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85909 : Forces 14 118 13 [1,7,6,12,9,0,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step85910 : Forces 14 118 13 [1,7,6,0,9,12,4,0,11,10,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step85911 : Forces 14 118 13 [1,7,6,0,9,0,4,12,11,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step85912 : Forces 14 118 13 [1,7,6,0,9,0,4,0,11,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47507 : Forces 14 118 12 [1,7,6,0,9,0,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step85908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85909⟩, True.intro⟩, step85910⟩, True.intro⟩, step85911⟩, True.intro⟩, True.intro⟩, step85912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47508 : Forces 14 118 12 [1,7,6,0,9,0,4,0,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25638 : Forces 14 118 11 [1,7,6,0,9,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47504⟩, True.intro⟩, step47505⟩, True.intro⟩, step47506⟩, step47507⟩, True.intro⟩, step47508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25639 : Forces 14 118 11 [1,7,6,0,9,0,4,0,0,0,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x36caa4a0e44731458a41842082102),(1,p 0xdaa992838f1cc5162106),(2,p 0xba6890838f18c5162106),(1,p 0xaa6890838f18c5162106),(2,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step13423 : Forces 14 118 10 [1,7,6,0,9,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25634⟩, True.intro⟩, step25635⟩, True.intro⟩, step25636⟩, step25637⟩, step25638⟩, step25639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13424 : Forces 14 118 10 [1,7,6,0,0,9,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step13425 : Forces 14 118 10 [1,7,6,0,0,0,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step25640 : Forces 14 118 11 [1,7,6,0,0,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step25641 : Forces 14 118 11 [1,7,6,10,0,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step47509 : Forces 14 118 12 [1,7,6,0,10,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47510 : Forces 14 118 12 [1,7,6,11,10,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step47511 : Forces 14 118 12 [1,7,6,0,10,11,4,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106)] ?_
  decide +kernel

theorem step47512 : Forces 14 118 12 [1,7,6,0,10,0,4,11,9,0,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x36d98a48a520528e4c831468a41852082902),(455,p 0x36a94a48f18c5162106),(454,p 0xdaa52923c63142108)] ?_
  decide +kernel

theorem step85913 : Forces 14 118 13 [1,7,6,0,10,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85914 : Forces 14 118 13 [1,7,6,12,10,0,4,0,9,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173626 : Forces 14 118 16 [1,7,6,0,10,12,4,0,9,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173627 : Forces 14 118 16 [1,7,6,15,10,12,4,0,9,11,0,2,3] [] Required := by
  refine priced 10001 [(376,p 0xd9ab50d5a4b948389418420a),(422,p 0xd9ab50c5a4a948389418420a),(94,p 0x6cd5a85ad24c941c420c),(235,p 0x3662d44c941c420c),(141,p 0x365ad44c841c420c),(47,p 0x356b26420e),(93,p 0xd5ac4210),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step184883 : Forces 14 118 18 [1,7,6,0,10,12,4,15,9,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184884 : Forces 14 118 18 [1,7,6,17,10,12,4,15,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 10 39 ?_
  decide +kernel

theorem step184885 : Forces 14 118 18 [1,7,6,0,10,12,4,15,9,11,17,2,3] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step180655 : Forces 14 118 17 [1,7,6,0,10,12,4,15,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step184883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173628 : Forces 14 118 16 [1,7,6,0,10,12,4,15,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180655
  decide +kernel

theorem step173629 : Forces 14 118 16 [1,7,6,0,10,12,4,0,9,11,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160525 : Forces 14 118 15 [1,7,6,0,10,12,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step173626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173628⟩, True.intro⟩, True.intro⟩, step173629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132516 : Forces 14 118 14 [1,7,6,0,10,12,4,0,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160525
  decide +kernel

theorem step85915 : Forces 14 118 13 [1,7,6,0,10,12,4,0,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132516
  decide +kernel

theorem step85916 : Forces 14 118 13 [1,7,6,0,10,0,4,12,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step85917 : Forces 14 118 13 [1,7,6,0,10,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47513 : Forces 14 118 12 [1,7,6,0,10,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step85913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85914⟩, True.intro⟩, step85915⟩, True.intro⟩, step85916⟩, True.intro⟩, True.intro⟩, step85917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47514 : Forces 14 118 12 [1,7,6,0,10,0,4,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25642 : Forces 14 118 11 [1,7,6,0,10,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47510⟩, True.intro⟩, step47511⟩, True.intro⟩, step47512⟩, True.intro⟩, step47513⟩, step47514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25643 : Forces 14 118 11 [1,7,6,0,0,10,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step25644 : Forces 14 118 11 [1,7,6,0,0,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step47515 : Forces 14 118 12 [1,7,6,0,0,0,4,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step47516 : Forces 14 118 12 [1,7,6,11,0,0,4,0,9,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4d11ca40a51852882942),(715,p 0x3662d44c941c89e2948)] ?_
  decide +kernel

theorem step85918 : Forces 14 118 13 [1,7,6,0,11,0,4,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85919 : Forces 14 118 13 [1,7,6,12,11,0,4,0,9,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173630 : Forces 14 118 16 [1,7,6,0,11,12,4,0,9,10,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173631 : Forces 14 118 16 [1,7,6,15,11,12,4,0,9,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step173632 : Forces 14 118 16 [1,7,6,0,11,12,4,15,9,10,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step173633 : Forces 14 118 16 [1,7,6,0,11,12,4,0,9,10,15,2,3] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step160526 : Forces 14 118 15 [1,7,6,0,11,12,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step173630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173632⟩, True.intro⟩, True.intro⟩, step173633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132517 : Forces 14 118 14 [1,7,6,0,11,12,4,0,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160526
  decide +kernel

theorem step85920 : Forces 14 118 13 [1,7,6,0,11,12,4,0,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132517
  decide +kernel

theorem step85921 : Forces 14 118 13 [1,7,6,0,11,0,4,12,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step85922 : Forces 14 118 13 [1,7,6,0,11,0,4,0,9,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47517 : Forces 14 118 12 [1,7,6,0,11,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step85918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85919⟩, True.intro⟩, step85920⟩, True.intro⟩, step85921⟩, True.intro⟩, True.intro⟩, step85922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85923 : Forces 14 118 13 [1,7,6,0,0,11,4,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85924 : Forces 14 118 13 [1,7,6,12,0,11,4,0,9,10,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step180656 : Forces 14 118 17 [1,7,6,0,12,11,4,0,9,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180657 : Forces 14 118 17 [1,7,6,16,12,11,4,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step184886 : Forces 14 118 18 [1,7,6,0,12,11,4,16,9,10,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184887 : Forces 14 118 18 [1,7,6,17,12,11,4,16,9,10,0,2,3] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step184888 : Forces 14 118 18 [1,7,6,0,12,11,4,16,9,10,17,2,3] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step180658 : Forces 14 118 17 [1,7,6,0,12,11,4,16,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step184886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180659 : Forces 14 118 17 [1,7,6,0,12,11,4,0,9,10,16,2,3] [] Required := by
  refine priced 6 [(1,p 0xa92838841858a41842082102)] ?_
  decide +kernel

theorem step173634 : Forces 14 118 16 [1,7,6,0,12,11,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step180656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180658⟩, True.intro⟩, True.intro⟩, step180659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160527 : Forces 14 118 15 [1,7,6,0,12,11,4,0,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step173634
  decide +kernel

theorem step132518 : Forces 14 118 14 [1,7,6,0,12,11,4,0,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160527
  decide +kernel

theorem step85925 : Forces 14 118 13 [1,7,6,0,12,11,4,0,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132518
  decide +kernel

theorem step85926 : Forces 14 118 13 [1,7,6,0,0,11,4,12,9,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85927 : Forces 14 118 13 [1,7,6,0,0,11,4,0,9,10,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47518 : Forces 14 118 12 [1,7,6,0,0,11,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step85923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85924⟩, step85925⟩, True.intro⟩, True.intro⟩, step85926⟩, True.intro⟩, True.intro⟩, step85927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47519 : Forces 14 118 12 [1,7,6,0,0,0,4,11,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a899e58a41842082102)] ?_
  decide +kernel

theorem step47520 : Forces 14 118 12 [1,7,6,0,0,0,4,0,9,10,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25645 : Forces 14 118 11 [1,7,6,0,0,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step47515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47516⟩, step47517⟩, step47518⟩, True.intro⟩, step47519⟩, True.intro⟩, True.intro⟩, step47520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25646 : Forces 14 118 11 [1,7,6,0,0,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 10000 [(526,p 0x36629254941c89e58a41842082102),(702,p 0x3252924c941c79658841842082102),(351,p 0x14a51325071e5922106),(2632,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step13426 : Forces 14 118 10 [1,7,6,0,0,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25641⟩, step25642⟩, step25643⟩, True.intro⟩, step25644⟩, True.intro⟩, step25645⟩, step25646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25647 : Forces 14 118 11 [1,7,6,0,0,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step25648 : Forces 14 118 11 [1,7,6,10,0,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step47521 : Forces 14 118 12 [1,7,6,0,10,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47522 : Forces 14 118 12 [1,7,6,11,10,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step47523 : Forces 14 118 12 [1,7,6,0,10,11,4,0,0,9,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x366ad46d5290712830841478c41852082902),(2,p 0x1b356a2a992838841858841842082102),(1,p 0x1ab59544841c2108),(3,p 0x264210)] ?_
  decide +kernel

theorem step47524 : Forces 14 118 12 [1,7,6,0,10,0,4,11,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step85928 : Forces 14 118 13 [1,7,6,0,10,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85929 : Forces 14 118 13 [1,7,6,12,10,0,4,0,11,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173635 : Forces 14 118 16 [1,7,6,0,10,12,4,0,11,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173636 : Forces 14 118 16 [1,7,6,15,10,12,4,0,11,9,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6cd5a862d254a41c420c),(1,p 0x4210)] ?_
  decide +kernel

theorem step173637 : Forces 14 118 16 [1,7,6,0,10,12,4,15,11,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step173638 : Forces 14 118 16 [1,7,6,0,10,12,4,0,11,9,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160528 : Forces 14 118 15 [1,7,6,0,10,12,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step173635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173637⟩, True.intro⟩, True.intro⟩, step173638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132519 : Forces 14 118 14 [1,7,6,0,10,12,4,0,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160528
  decide +kernel

theorem step85930 : Forces 14 118 13 [1,7,6,0,10,12,4,0,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132519
  decide +kernel

theorem step85931 : Forces 14 118 13 [1,7,6,0,10,0,4,12,11,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step85932 : Forces 14 118 13 [1,7,6,0,10,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47525 : Forces 14 118 12 [1,7,6,0,10,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step85928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85929⟩, True.intro⟩, step85930⟩, True.intro⟩, step85931⟩, True.intro⟩, True.intro⟩, step85932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47526 : Forces 14 118 12 [1,7,6,0,10,0,4,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25649 : Forces 14 118 11 [1,7,6,0,10,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47522⟩, True.intro⟩, step47523⟩, True.intro⟩, step47524⟩, step47525⟩, True.intro⟩, step47526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25650 : Forces 14 118 11 [1,7,6,0,0,10,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step25651 : Forces 14 118 11 [1,7,6,0,0,0,4,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step47527 : Forces 14 118 12 [1,7,6,0,0,0,4,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step47528 : Forces 14 118 12 [1,7,6,11,0,0,4,0,10,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4d11ca40a51852882942),(715,p 0x3662d44c941c89e2948)] ?_
  decide +kernel

theorem step85933 : Forces 14 118 13 [1,7,6,0,11,0,4,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85934 : Forces 14 118 13 [1,7,6,12,11,0,4,0,10,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173639 : Forces 14 118 16 [1,7,6,0,11,12,4,0,10,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173640 : Forces 14 118 16 [1,7,6,15,11,12,4,0,10,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step173641 : Forces 14 118 16 [1,7,6,0,11,12,4,15,10,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step173642 : Forces 14 118 16 [1,7,6,0,11,12,4,0,10,9,15,2,3] [] Required := by
  refine priced 6 [(1,p 0xa92838841858a41842082102)] ?_
  decide +kernel

theorem step160529 : Forces 14 118 15 [1,7,6,0,11,12,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step173639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173641⟩, True.intro⟩, True.intro⟩, step173642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132520 : Forces 14 118 14 [1,7,6,0,11,12,4,0,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160529
  decide +kernel

theorem step85935 : Forces 14 118 13 [1,7,6,0,11,12,4,0,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132520
  decide +kernel

theorem step85936 : Forces 14 118 13 [1,7,6,0,11,0,4,12,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step85937 : Forces 14 118 13 [1,7,6,0,11,0,4,0,10,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47529 : Forces 14 118 12 [1,7,6,0,11,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step85933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85934⟩, True.intro⟩, step85935⟩, True.intro⟩, step85936⟩, True.intro⟩, True.intro⟩, step85937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85938 : Forces 14 118 13 [1,7,6,0,0,11,4,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85939 : Forces 14 118 13 [1,7,6,12,0,11,4,0,10,9,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step180660 : Forces 14 118 17 [1,7,6,0,12,11,4,0,10,9,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180661 : Forces 14 118 17 [1,7,6,16,12,11,4,0,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step184889 : Forces 14 118 18 [1,7,6,0,12,11,4,16,10,9,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184890 : Forces 14 118 18 [1,7,6,17,12,11,4,16,10,9,0,2,3] [] Required := by
  refine collision 2 5 7 10 35 ?_
  decide +kernel

theorem step184891 : Forces 14 118 18 [1,7,6,0,12,11,4,16,10,9,17,2,3] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step180662 : Forces 14 118 17 [1,7,6,0,12,11,4,16,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step184889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180663 : Forces 14 118 17 [1,7,6,0,12,11,4,0,10,9,16,2,3] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step173643 : Forces 14 118 16 [1,7,6,0,12,11,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step180660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180662⟩, True.intro⟩, True.intro⟩, step180663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160530 : Forces 14 118 15 [1,7,6,0,12,11,4,0,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step173643
  decide +kernel

theorem step132521 : Forces 14 118 14 [1,7,6,0,12,11,4,0,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step160530
  decide +kernel

theorem step85940 : Forces 14 118 13 [1,7,6,0,12,11,4,0,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step132521
  decide +kernel

theorem step85941 : Forces 14 118 13 [1,7,6,0,0,11,4,12,10,9,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85942 : Forces 14 118 13 [1,7,6,0,0,11,4,0,10,9,12,2,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step47530 : Forces 14 118 12 [1,7,6,0,0,11,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step85938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85939⟩, step85940⟩, True.intro⟩, True.intro⟩, step85941⟩, True.intro⟩, True.intro⟩, step85942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47531 : Forces 14 118 12 [1,7,6,0,0,0,4,11,10,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a899e58a41842082102)] ?_
  decide +kernel

theorem step47532 : Forces 14 118 12 [1,7,6,0,0,0,4,0,10,9,11,2,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step25652 : Forces 14 118 11 [1,7,6,0,0,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step47527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47528⟩, step47529⟩, step47530⟩, True.intro⟩, step47531⟩, True.intro⟩, True.intro⟩, step47532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25653 : Forces 14 118 11 [1,7,6,0,0,0,4,0,0,9,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c9a278a41852082902),(357,p 0x154c941c89e58841842082102),(358,p 0x5532507227962106)] ?_
  decide +kernel

theorem step13427 : Forces 14 118 10 [1,7,6,0,0,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25648⟩, step25649⟩, step25650⟩, True.intro⟩, step25651⟩, step25652⟩, True.intro⟩, step25653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13428 : Forces 14 118 10 [1,7,6,0,0,0,4,0,0,0,9,2,3] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step6352 : Forces 14 118 9 [1,7,6,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13422⟩, step13423⟩, step13424⟩, True.intro⟩, step13425⟩, step13426⟩, step13427⟩, step13428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2749 : Forces 14 118 8 [1,7,6,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6352
  decide +kernel

theorem step2750 : Forces 14 118 8 [1,0,6,7,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db5ca41c9a2394818a3162882),(288,p 0x1b6d554941c89e314814a3122082),(385,p 0xdb6aaa4a0e44f18a4122082),(288,p 0xdaaaa6420e3cd14a4122082),(96,p 0x36aa6990838f18a50e1882)] ?_
  decide +kernel

theorem step6353 : Forces 14 118 9 [1,0,6,0,7,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25654 : Forces 14 118 11 [1,8,6,0,7,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step25655 : Forces 14 118 11 [1,8,6,10,7,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step25656 : Forces 14 118 11 [1,8,6,0,7,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step25657 : Forces 14 118 11 [1,8,6,0,7,0,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step47533 : Forces 14 118 12 [1,8,6,0,7,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47534 : Forces 14 118 12 [1,8,6,11,7,0,4,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step47535 : Forces 14 118 12 [1,8,6,0,7,11,4,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47536 : Forces 14 118 12 [1,8,6,0,7,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47537 : Forces 14 118 12 [1,8,6,0,7,0,4,0,10,11,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831478a41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step47538 : Forces 14 118 12 [1,8,6,0,7,0,4,0,10,0,11,2,3] [] Required := by
  refine priced 25 [(1,p 0x1b35492a4a0e44731478a41852082902),(1,p 0x1b3149264a0e44731458a41842082102),(4,p 0xa52889083873182108),(1,p 0xa52889083863182108),(4,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step25658 : Forces 14 118 11 [1,8,6,0,7,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47534⟩, True.intro⟩, step47535⟩, True.intro⟩, step47536⟩, True.intro⟩, step47537⟩, step47538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47539 : Forces 14 118 12 [1,8,6,0,7,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47540 : Forces 14 118 12 [1,8,6,11,7,0,4,0,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step47541 : Forces 14 118 12 [1,8,6,0,7,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47542 : Forces 14 118 12 [1,8,6,0,7,0,4,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47543 : Forces 14 118 12 [1,8,6,0,7,0,4,0,11,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step47544 : Forces 14 118 12 [1,8,6,0,7,0,4,0,0,10,11,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdaa520e4c831478a41852082902),(357,p 0xaa64a0e44731458841842082102),(358,p 0x2a99283911cc5162106)] ?_
  decide +kernel

theorem step25659 : Forces 14 118 11 [1,8,6,0,7,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47540⟩, True.intro⟩, step47541⟩, True.intro⟩, step47542⟩, step47543⟩, True.intro⟩, step47544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25660 : Forces 14 118 11 [1,8,6,0,7,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13429 : Forces 14 118 10 [1,8,6,0,7,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25655⟩, True.intro⟩, step25656⟩, True.intro⟩, step25657⟩, step25658⟩, step25659⟩, step25660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6354 : Forces 14 118 9 [1,8,6,0,7,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13429
  decide +kernel

theorem step6355 : Forces 14 118 9 [1,0,6,8,7,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6356 : Forces 14 118 9 [1,0,6,0,7,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(161,p 0xdb6db2520e29061482911c831e3882),(162,p 0xdb6dae520e290612828f1c831a3082),(129,p 0xdb6dae520e250610828f1883162882),(161,p 0xdb6daa520e250610828f1883162882),(387,p 0x6d9553210710830b10830e1882),(65,p 0xdaaaa6420e10840e1882),(516,p 0xdaaaa2420e10840e1882),(64,p 0xdaa9a2420e10840e1882)] ?_
  decide +kernel

theorem step6357 : Forces 14 118 9 [1,0,6,0,7,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10003 [(188,p 0xdb6d96940a49c990628f1883162882),(38,p 0xdb6a94940a49c990628d1483122082),(676,p 0xdb6a94940a49c890628b1483122082),(301,p 0xdb6a92940949c88e628b1483122082),(226,p 0xdaea92940949c88e628b10830e1882),(376,p 0xdaaa92940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step6358 : Forces 14 118 9 [1,0,6,0,7,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(472,p 0xdb66a9254a41c990628f1883162882),(283,p 0xdb66a9254a41c990628d1483162882),(188,p 0xdb252924c941c88e628b10830e1882),(283,p 0xdb252924c941c78e628b10830e1882),(189,p 0xdaa52924c941c78e628b10830e1882),(94,p 0x36a94a49325070e630b10830e1882)] ?_
  decide +kernel

theorem step6359 : Forces 14 118 9 [1,0,6,0,7,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6360 : Forces 14 118 9 [1,0,6,0,7,0,4,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(57,p 0x6db5ca41c990628f1c83162882),(57,p 0x6db54a41c890628f1883162882),(170,p 0x6db54a41c890628d1483162882),(57,p 0x6d94c941c890628d1483162882),(625,p 0x6d54c941c78e628b14830e1882),(568,p 0x6534c941c78e628b14830e1882),(625,p 0x6534c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step2751 : Forces 14 118 8 [1,0,6,0,7,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6354⟩, True.intro⟩, step6355⟩, True.intro⟩, step6356⟩, True.intro⟩, step6357⟩, step6358⟩, step6359⟩, step6360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2752 : Forces 14 118 8 [1,0,6,0,0,7,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(503,p 0x1b6db54a41c520c44f1c83162882),(67,p 0x1b6db54a41c4a0c44f1883122082),(336,p 0x1b6d54c941c420c3cb1083122082),(336,p 0x1b5d54c841c420c3c910830e1882),(335,p 0xdaaaa6420e34910830e1882),(168,p 0xdaaaa2420e34910830e1882),(101,p 0x1525290a1082)] ?_
  decide +kernel

theorem step2753 : Forces 14 118 8 [1,0,6,0,0,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10002 [(146,p 0x1b6db2d2814939344f1883162882),(97,p 0x1b6d9292814939344d1483162882),(437,p 0x1b6d5292814939344d1483122082),(97,p 0x1b6d5292814939344b1483122082),(485,p 0x1b6d529281293913cb1483122082),(194,p 0x1b5d5252812938f34910830e1882),(292,p 0xdaa992940f2c910830e1882)] ?_
  decide +kernel

theorem step2754 : Forces 14 118 8 [1,0,6,0,0,0,4,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6cd524a94839344f1483162882),(834,p 0x1b54a524990838f34910830e1882)] ?_
  decide +kernel

end Pure14L118
