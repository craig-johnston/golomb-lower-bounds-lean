import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32407 : Forces 14 118 11 [1,3,9,0,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step32408 : Forces 14 118 11 [1,3,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6db2d492a520e44f18a40a51852882942),(1,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step60852 : Forces 14 118 12 [1,3,9,0,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step60853 : Forces 14 118 12 [1,3,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step60854 : Forces 14 118 12 [1,3,9,0,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step60855 : Forces 14 118 12 [1,3,9,0,10,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step166308 : Forces 14 118 15 [1,3,9,0,10,0,6,0,8,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step166309 : Forces 14 118 15 [1,3,9,14,10,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step176579 : Forces 14 118 16 [1,3,9,0,10,14,6,0,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176580 : Forces 14 118 16 [1,3,9,15,10,14,6,0,8,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step182506 : Forces 14 118 17 [1,3,9,0,10,14,6,15,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182507 : Forces 14 118 17 [1,3,9,16,10,14,6,15,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 10 40 ?_
  decide +kernel

theorem step182508 : Forces 14 118 17 [1,3,9,0,10,14,6,15,8,11,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176581 : Forces 14 118 16 [1,3,9,0,10,14,6,15,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176582 : Forces 14 118 16 [1,3,9,0,10,14,6,0,8,11,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166310 : Forces 14 118 15 [1,3,9,0,10,14,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176581⟩, True.intro⟩, True.intro⟩, step176582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176583 : Forces 14 118 16 [1,3,9,0,10,0,6,14,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176584 : Forces 14 118 16 [1,3,9,15,10,0,6,14,8,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step182509 : Forces 14 118 17 [1,3,9,0,10,15,6,14,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182510 : Forces 14 118 17 [1,3,9,16,10,15,6,14,8,11,0,5,2] [] Required := by
  refine collision 0 5 6 10 39 ?_
  decide +kernel

theorem step182511 : Forces 14 118 17 [1,3,9,0,10,15,6,14,8,11,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176585 : Forces 14 118 16 [1,3,9,0,10,15,6,14,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176586 : Forces 14 118 16 [1,3,9,0,10,0,6,14,8,11,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step166311 : Forces 14 118 15 [1,3,9,0,10,0,6,14,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176584⟩, True.intro⟩, step176585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166312 : Forces 14 118 15 [1,3,9,0,10,0,6,0,8,11,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step144988 : Forces 14 118 14 [1,3,9,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step166308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166309⟩, True.intro⟩, step166310⟩, True.intro⟩, step166311⟩, True.intro⟩, True.intro⟩, step166312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105067 : Forces 14 118 13 [1,3,9,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step144988
  decide +kernel

theorem step60856 : Forces 14 118 12 [1,3,9,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step105067
  decide +kernel

theorem step60857 : Forces 14 118 12 [1,3,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32409 : Forces 14 118 11 [1,3,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60853⟩, True.intro⟩, step60854⟩, True.intro⟩, step60855⟩, True.intro⟩, step60856⟩, step60857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32410 : Forces 14 118 11 [1,3,9,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step32411 : Forces 14 118 11 [1,3,9,0,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b5ca52479a58841842082102),(1,p 0x1954a5247962108),(1,p 0x1754a5247962108),(1,p 0x5ca5286962108)] ?_
  decide +kernel

theorem step60858 : Forces 14 118 12 [1,3,9,0,0,0,6,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step60859 : Forces 14 118 12 [1,3,9,11,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step166313 : Forces 14 118 15 [1,3,9,0,11,0,6,0,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step166314 : Forces 14 118 15 [1,3,9,14,11,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step176587 : Forces 14 118 16 [1,3,9,0,11,14,6,0,8,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step182512 : Forces 14 118 17 [1,3,9,15,11,14,6,0,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182513 : Forces 14 118 17 [1,3,9,15,11,14,6,16,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step182514 : Forces 14 118 17 [1,3,9,15,11,14,6,0,8,10,16,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step176588 : Forces 14 118 16 [1,3,9,15,11,14,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182513⟩, True.intro⟩, True.intro⟩, step182514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182515 : Forces 14 118 17 [1,3,9,0,11,14,6,15,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182516 : Forces 14 118 17 [1,3,9,16,11,14,6,15,8,10,0,5,2] [] Required := by
  refine collision 1 5 6 10 39 ?_
  decide +kernel

theorem step182517 : Forces 14 118 17 [1,3,9,0,11,14,6,15,8,10,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176589 : Forces 14 118 16 [1,3,9,0,11,14,6,15,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176590 : Forces 14 118 16 [1,3,9,0,11,14,6,0,8,10,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166315 : Forces 14 118 15 [1,3,9,0,11,14,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step176587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176589⟩, True.intro⟩, True.intro⟩, step176590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176591 : Forces 14 118 16 [1,3,9,0,11,0,6,14,8,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176592 : Forces 14 118 16 [1,3,9,15,11,0,6,14,8,10,0,5,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step176593 : Forces 14 118 16 [1,3,9,0,11,15,6,14,8,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step176594 : Forces 14 118 16 [1,3,9,0,11,0,6,14,8,10,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step166316 : Forces 14 118 15 [1,3,9,0,11,0,6,14,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step176591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176592⟩, True.intro⟩, step176593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166317 : Forces 14 118 15 [1,3,9,0,11,0,6,0,8,10,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step144989 : Forces 14 118 14 [1,3,9,0,11,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step166313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166314⟩, True.intro⟩, step166315⟩, True.intro⟩, step166316⟩, True.intro⟩, True.intro⟩, step166317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105068 : Forces 14 118 13 [1,3,9,0,11,0,6,0,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step144989
  decide +kernel

theorem step60860 : Forces 14 118 12 [1,3,9,0,11,0,6,0,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step105068
  decide +kernel

theorem step60861 : Forces 14 118 12 [1,3,9,0,0,11,6,0,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step60862 : Forces 14 118 12 [1,3,9,0,0,0,6,11,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a49a268a41852082902),(1,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step60863 : Forces 14 118 12 [1,3,9,0,0,0,6,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32412 : Forces 14 118 11 [1,3,9,0,0,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step60858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60859⟩, step60860⟩, step60861⟩, True.intro⟩, step60862⟩, True.intro⟩, True.intro⟩, step60863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32413 : Forces 14 118 11 [1,3,9,0,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(3,p 0x325a924c941c79e58841842082102),(1,p 0x2e52924c941c79a58841842082102),(2,p 0x2a52924c841c7962108),(3,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step17457 : Forces 14 118 10 [1,3,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32408⟩, step32409⟩, step32410⟩, True.intro⟩, step32411⟩, True.intro⟩, step32412⟩, step32413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32414 : Forces 14 118 11 [1,3,0,9,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32415 : Forces 14 118 11 [1,3,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step60864 : Forces 14 118 12 [1,3,0,9,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60865 : Forces 14 118 12 [1,3,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step105069 : Forces 14 118 13 [1,3,0,9,10,11,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step105070 : Forces 14 118 13 [1,3,12,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step144990 : Forces 14 118 14 [1,3,0,9,10,11,6,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144991 : Forces 14 118 14 [1,3,13,9,10,11,6,12,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step144992 : Forces 14 118 14 [1,3,0,9,10,11,6,12,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144993 : Forces 14 118 14 [1,3,0,9,10,11,6,12,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105071 : Forces 14 118 13 [1,3,0,9,10,11,6,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step144990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144992⟩, step144993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105072 : Forces 14 118 13 [1,3,0,9,10,11,6,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105073 : Forces 14 118 13 [1,3,0,9,10,11,6,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60866 : Forces 14 118 12 [1,3,0,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105071⟩, True.intro⟩, step105072⟩, step105073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60867 : Forces 14 118 12 [1,3,0,9,10,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step60868 : Forces 14 118 12 [1,3,0,9,10,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step105074 : Forces 14 118 13 [1,3,0,9,10,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105075 : Forces 14 118 13 [1,3,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step105076 : Forces 14 118 13 [1,3,0,9,10,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105077 : Forces 14 118 13 [1,3,0,9,10,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step105078 : Forces 14 118 13 [1,3,0,9,10,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60869 : Forces 14 118 12 [1,3,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step105074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105075⟩, True.intro⟩, True.intro⟩, step105076⟩, True.intro⟩, step105077⟩, True.intro⟩, step105078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32416 : Forces 14 118 11 [1,3,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60865⟩, True.intro⟩, True.intro⟩, step60866⟩, True.intro⟩, step60867⟩, True.intro⟩, step60868⟩, step60869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60870 : Forces 14 118 12 [1,3,0,9,0,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60871 : Forces 14 118 12 [1,3,11,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step105079 : Forces 14 118 13 [1,3,0,9,11,10,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step105080 : Forces 14 118 13 [1,3,12,9,11,10,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105081 : Forces 14 118 13 [1,3,0,9,11,10,6,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step105082 : Forces 14 118 13 [1,3,0,9,11,10,6,0,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step144994 : Forces 14 118 14 [1,3,0,9,11,10,6,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144995 : Forces 14 118 14 [1,3,13,9,11,10,6,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144996 : Forces 14 118 14 [1,3,0,9,11,10,6,13,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step144997 : Forces 14 118 14 [1,3,0,9,11,10,6,0,8,13,12,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step105083 : Forces 14 118 13 [1,3,0,9,11,10,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step144994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144996⟩, True.intro⟩, step144997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60872 : Forces 14 118 12 [1,3,0,9,11,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105081⟩, True.intro⟩, step105082⟩, step105083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105084 : Forces 14 118 13 [1,3,0,9,0,10,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105085 : Forces 14 118 13 [1,3,12,9,0,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step144998 : Forces 14 118 14 [1,3,0,9,12,10,6,11,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144999 : Forces 14 118 14 [1,3,13,9,12,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step145000 : Forces 14 118 14 [1,3,0,9,12,10,6,11,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step166318 : Forces 14 118 15 [1,3,0,9,12,10,6,11,8,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166319 : Forces 14 118 15 [1,3,14,9,12,10,6,11,8,0,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166320 : Forces 14 118 15 [1,3,0,9,12,10,6,11,8,14,13,5,2] [] Required := by
  refine collision 5 8 9 11 27 ?_
  decide +kernel

theorem step145001 : Forces 14 118 14 [1,3,0,9,12,10,6,11,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step166318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105086 : Forces 14 118 13 [1,3,0,9,12,10,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step144998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145000⟩, step145001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145002 : Forces 14 118 14 [1,3,0,9,0,10,6,11,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145003 : Forces 14 118 14 [1,3,13,9,0,10,6,11,8,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step145004 : Forces 14 118 14 [1,3,0,9,13,10,6,11,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step145005 : Forces 14 118 14 [1,3,0,9,0,10,6,11,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105087 : Forces 14 118 13 [1,3,0,9,0,10,6,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145003⟩, True.intro⟩, step145004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105088 : Forces 14 118 13 [1,3,0,9,0,10,6,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60873 : Forces 14 118 12 [1,3,0,9,0,10,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105085⟩, True.intro⟩, step105086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105087⟩, step105088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105089 : Forces 14 118 13 [1,3,0,9,0,10,6,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105090 : Forces 14 118 13 [1,3,12,9,0,10,6,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105091 : Forces 14 118 13 [1,3,0,9,12,10,6,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145006 : Forces 14 118 14 [1,3,0,9,0,10,6,12,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145007 : Forces 14 118 14 [1,3,13,9,0,10,6,12,8,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step145008 : Forces 14 118 14 [1,3,0,9,13,10,6,12,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145009 : Forces 14 118 14 [1,3,0,9,0,10,6,12,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105092 : Forces 14 118 13 [1,3,0,9,0,10,6,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step145006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145007⟩, True.intro⟩, step145008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105093 : Forces 14 118 13 [1,3,0,9,0,10,6,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60874 : Forces 14 118 12 [1,3,0,9,0,10,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105090⟩, True.intro⟩, step105091⟩, True.intro⟩, True.intro⟩, step105092⟩, True.intro⟩, True.intro⟩, step105093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60875 : Forces 14 118 12 [1,3,0,9,0,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32417 : Forces 14 118 11 [1,3,0,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60871⟩, True.intro⟩, step60872⟩, True.intro⟩, True.intro⟩, step60873⟩, True.intro⟩, step60874⟩, step60875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60876 : Forces 14 118 12 [1,3,0,9,0,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step60877 : Forces 14 118 12 [1,3,11,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step105094 : Forces 14 118 13 [1,3,0,9,11,0,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step105095 : Forces 14 118 13 [1,3,12,9,11,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step105096 : Forces 14 118 13 [1,3,0,9,11,12,6,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105097 : Forces 14 118 13 [1,3,0,9,11,0,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step145010 : Forces 14 118 14 [1,3,0,9,11,0,6,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145011 : Forces 14 118 14 [1,3,13,9,11,0,6,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145012 : Forces 14 118 14 [1,3,0,9,11,13,6,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step145013 : Forces 14 118 14 [1,3,0,9,11,0,6,10,8,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step105098 : Forces 14 118 13 [1,3,0,9,11,0,6,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step145010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145011⟩, True.intro⟩, True.intro⟩, step145012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60878 : Forces 14 118 12 [1,3,0,9,11,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105095⟩, True.intro⟩, True.intro⟩, step105096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105097⟩, step105098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105099 : Forces 14 118 13 [1,3,0,9,0,11,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105100 : Forces 14 118 13 [1,3,12,9,0,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step145014 : Forces 14 118 14 [1,3,0,9,12,11,6,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145015 : Forces 14 118 14 [1,3,13,9,12,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145016 : Forces 14 118 14 [1,3,0,9,12,11,6,10,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145017 : Forces 14 118 14 [1,3,0,9,12,11,6,10,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105101 : Forces 14 118 13 [1,3,0,9,12,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145016⟩, step145017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145018 : Forces 14 118 14 [1,3,0,9,0,11,6,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145019 : Forces 14 118 14 [1,3,13,9,0,11,6,10,8,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145020 : Forces 14 118 14 [1,3,0,9,13,11,6,10,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step145021 : Forces 14 118 14 [1,3,0,9,0,11,6,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105102 : Forces 14 118 13 [1,3,0,9,0,11,6,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145019⟩, True.intro⟩, step145020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105103 : Forces 14 118 13 [1,3,0,9,0,11,6,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60879 : Forces 14 118 12 [1,3,0,9,0,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105100⟩, True.intro⟩, step105101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105102⟩, step105103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105104 : Forces 14 118 13 [1,3,0,9,0,0,6,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105105 : Forces 14 118 13 [1,3,12,9,0,0,6,10,8,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step105106 : Forces 14 118 13 [1,3,0,9,12,0,6,10,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105107 : Forces 14 118 13 [1,3,0,9,0,12,6,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105108 : Forces 14 118 13 [1,3,0,9,0,0,6,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60880 : Forces 14 118 12 [1,3,0,9,0,0,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105105⟩, True.intro⟩, step105106⟩, step105107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60881 : Forces 14 118 12 [1,3,0,9,0,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32418 : Forces 14 118 11 [1,3,0,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60877⟩, True.intro⟩, step60878⟩, step60879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60880⟩, step60881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60882 : Forces 14 118 12 [1,3,0,9,0,0,6,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60883 : Forces 14 118 12 [1,3,11,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692a520e4cf1ca40a51852882942),(167,p 0x366ad42d692a520e4cf1ca40a51852882942),(333,p 0x365ad454941c89a2948)] ?_
  decide +kernel

theorem step60884 : Forces 14 118 12 [1,3,0,9,11,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step105109 : Forces 14 118 13 [1,3,0,9,0,11,6,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step145022 : Forces 14 118 14 [1,3,12,9,0,11,6,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step145023 : Forces 14 118 14 [1,3,12,9,13,11,6,0,8,10,0,5,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step145024 : Forces 14 118 14 [1,3,12,9,0,11,6,13,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step145025 : Forces 14 118 14 [1,3,12,9,0,11,6,0,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step105110 : Forces 14 118 13 [1,3,12,9,0,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step145022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145023⟩, True.intro⟩, True.intro⟩, step145024⟩, True.intro⟩, True.intro⟩, step145025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105111 : Forces 14 118 13 [1,3,0,9,12,11,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105112 : Forces 14 118 13 [1,3,0,9,0,11,6,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105113 : Forces 14 118 13 [1,3,0,9,0,11,6,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60885 : Forces 14 118 12 [1,3,0,9,0,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105110⟩, True.intro⟩, step105111⟩, True.intro⟩, True.intro⟩, step105112⟩, True.intro⟩, True.intro⟩, step105113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105114 : Forces 14 118 13 [1,3,0,9,0,0,6,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105115 : Forces 14 118 13 [1,3,12,9,0,0,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step105116 : Forces 14 118 13 [1,3,0,9,12,0,6,11,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105117 : Forces 14 118 13 [1,3,0,9,0,12,6,11,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105118 : Forces 14 118 13 [1,3,0,9,0,0,6,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60886 : Forces 14 118 12 [1,3,0,9,0,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105115⟩, True.intro⟩, step105116⟩, step105117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60887 : Forces 14 118 12 [1,3,0,9,0,0,6,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32419 : Forces 14 118 11 [1,3,0,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step60882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60883⟩, True.intro⟩, step60884⟩, step60885⟩, True.intro⟩, step60886⟩, True.intro⟩, True.intro⟩, step60887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60888 : Forces 14 118 12 [1,3,0,9,0,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60889 : Forces 14 118 12 [1,3,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step105119 : Forces 14 118 13 [1,3,0,9,11,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105120 : Forces 14 118 13 [1,3,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step145026 : Forces 14 118 14 [1,3,0,9,11,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145027 : Forces 14 118 14 [1,3,13,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step166321 : Forces 14 118 15 [1,3,0,9,11,12,6,13,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166322 : Forces 14 118 15 [1,3,14,9,11,12,6,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step166323 : Forces 14 118 15 [1,3,0,9,11,12,6,13,8,14,10,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step145028 : Forces 14 118 14 [1,3,0,9,11,12,6,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step166321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145029 : Forces 14 118 14 [1,3,0,9,11,12,6,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step105121 : Forces 14 118 13 [1,3,0,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step145026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145028⟩, True.intro⟩, step145029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105122 : Forces 14 118 13 [1,3,0,9,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step105123 : Forces 14 118 13 [1,3,0,9,11,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step60890 : Forces 14 118 12 [1,3,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step105119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105120⟩, True.intro⟩, True.intro⟩, step105121⟩, True.intro⟩, step105122⟩, True.intro⟩, step105123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60891 : Forces 14 118 12 [1,3,0,9,0,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60892 : Forces 14 118 12 [1,3,0,9,0,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step60893 : Forces 14 118 12 [1,3,0,9,0,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32420 : Forces 14 118 11 [1,3,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step60888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60889⟩, True.intro⟩, step60890⟩, step60891⟩, True.intro⟩, step60892⟩, True.intro⟩, step60893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17458 : Forces 14 118 10 [1,3,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32415⟩, True.intro⟩, step32416⟩, step32417⟩, True.intro⟩, step32418⟩, True.intro⟩, step32419⟩, step32420⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
