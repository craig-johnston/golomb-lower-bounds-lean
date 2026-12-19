import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32491 : Forces 14 118 11 [1,3,0,0,0,0,6,0,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step61146 : Forces 14 118 12 [1,3,10,0,0,0,6,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step61147 : Forces 14 118 12 [1,3,10,11,0,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step105651 : Forces 14 118 13 [1,3,10,0,11,0,6,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105652 : Forces 14 118 13 [1,3,10,12,11,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step176667 : Forces 14 118 16 [1,3,10,0,11,12,6,0,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176668 : Forces 14 118 16 [1,3,10,15,11,12,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step182558 : Forces 14 118 17 [1,3,10,0,11,12,6,15,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182559 : Forces 14 118 17 [1,3,10,16,11,12,6,15,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step182560 : Forces 14 118 17 [1,3,10,0,11,12,6,15,9,8,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step176669 : Forces 14 118 16 [1,3,10,0,11,12,6,15,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176670 : Forces 14 118 16 [1,3,10,0,11,12,6,0,9,8,15,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step166376 : Forces 14 118 15 [1,3,10,0,11,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176669⟩, True.intro⟩, True.intro⟩, step176670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145426 : Forces 14 118 14 [1,3,10,0,11,12,6,0,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166376
  decide +kernel

theorem step105653 : Forces 14 118 13 [1,3,10,0,11,12,6,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145426
  decide +kernel

theorem step176671 : Forces 14 118 16 [1,3,10,0,11,0,6,12,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176672 : Forces 14 118 16 [1,3,10,15,11,0,6,12,9,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step176673 : Forces 14 118 16 [1,3,10,0,11,15,6,12,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176674 : Forces 14 118 16 [1,3,10,0,11,0,6,12,9,8,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902)] ?_
  decide +kernel

theorem step166377 : Forces 14 118 15 [1,3,10,0,11,0,6,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176672⟩, True.intro⟩, step176673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145427 : Forces 14 118 14 [1,3,10,0,11,0,6,12,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166377
  decide +kernel

theorem step105654 : Forces 14 118 13 [1,3,10,0,11,0,6,12,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145427
  decide +kernel

theorem step105655 : Forces 14 118 13 [1,3,10,0,11,0,6,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61148 : Forces 14 118 12 [1,3,10,0,11,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105652⟩, True.intro⟩, step105653⟩, True.intro⟩, step105654⟩, True.intro⟩, True.intro⟩, step105655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61149 : Forces 14 118 12 [1,3,10,0,0,11,6,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step61150 : Forces 14 118 12 [1,3,10,0,0,0,6,11,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step61151 : Forces 14 118 12 [1,3,10,0,0,0,6,0,9,8,11,5,2] [] Required := by
  refine priced 10002 [(517,p 0x5ca41c9a278c41852082902),(62,p 0x54941c8a278a41852082902),(27,p 0x54941c89e68a41852082902),(418,p 0x54941c89e68841842082102),(27,p 0x4c941c79e68841842082102),(10,p 0x4c841c79a3108),(99,p 0x4c841c79a2908),(275,p 0x4c841c79a2108),(89,p 0x4c841c69a2108),(10,p 0x44841c6962108),(179,p 0x84206962108)] ?_
  decide +kernel

theorem step32492 : Forces 14 118 11 [1,3,10,0,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step61146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61147⟩, step61148⟩, step61149⟩, True.intro⟩, step61150⟩, True.intro⟩, True.intro⟩, step61151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61152 : Forces 14 118 12 [1,3,0,10,0,0,6,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step105656 : Forces 14 118 13 [1,3,11,10,0,0,6,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4d11ca40c51852882942),(2,p 0x366ad454941c89e3148),(2,p 0x1ab59321071e314a)] ?_
  decide +kernel

theorem step105657 : Forces 14 118 13 [1,3,11,10,12,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step145428 : Forces 14 118 14 [1,3,11,10,0,12,6,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step145429 : Forces 14 118 14 [1,3,11,10,13,12,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 6 25 ?_
  decide +kernel

theorem step182561 : Forces 14 118 17 [1,3,11,10,0,12,6,13,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182562 : Forces 14 118 17 [1,3,11,10,16,12,6,13,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 28 ?_
  decide +kernel

theorem step182563 : Forces 14 118 17 [1,3,11,10,0,12,6,13,9,8,16,5,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step176675 : Forces 14 118 16 [1,3,11,10,0,12,6,13,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166378 : Forces 14 118 15 [1,3,11,10,0,12,6,13,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176675
  decide +kernel

theorem step145430 : Forces 14 118 14 [1,3,11,10,0,12,6,13,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166378
  decide +kernel

theorem step145431 : Forces 14 118 14 [1,3,11,10,0,12,6,0,9,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105658 : Forces 14 118 13 [1,3,11,10,0,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step145428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145429⟩, True.intro⟩, True.intro⟩, step145430⟩, True.intro⟩, True.intro⟩, step145431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105659 : Forces 14 118 13 [1,3,11,10,0,0,6,12,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step105660 : Forces 14 118 13 [1,3,11,10,0,0,6,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61153 : Forces 14 118 12 [1,3,11,10,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105657⟩, step105658⟩, True.intro⟩, step105659⟩, True.intro⟩, True.intro⟩, step105660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61154 : Forces 14 118 12 [1,3,0,10,11,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step61155 : Forces 14 118 12 [1,3,0,10,0,11,6,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step61156 : Forces 14 118 12 [1,3,0,10,0,0,6,11,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step61157 : Forces 14 118 12 [1,3,0,10,0,0,6,0,9,8,11,5,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step32493 : Forces 14 118 11 [1,3,0,10,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step61152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61153⟩, True.intro⟩, step61154⟩, step61155⟩, True.intro⟩, step61156⟩, True.intro⟩, True.intro⟩, step61157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61158 : Forces 14 118 12 [1,3,0,0,10,0,6,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step105661 : Forces 14 118 13 [1,3,11,0,10,0,6,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105662 : Forces 14 118 13 [1,3,11,12,10,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step145432 : Forces 14 118 14 [1,3,11,0,10,12,6,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145433 : Forces 14 118 14 [1,3,11,13,10,12,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step145434 : Forces 14 118 14 [1,3,11,0,10,12,6,13,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step145435 : Forces 14 118 14 [1,3,11,0,10,12,6,0,9,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105663 : Forces 14 118 13 [1,3,11,0,10,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step145432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145434⟩, True.intro⟩, True.intro⟩, step145435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145436 : Forces 14 118 14 [1,3,11,0,10,0,6,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step145437 : Forces 14 118 14 [1,3,11,13,10,0,6,12,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step145438 : Forces 14 118 14 [1,3,11,0,10,13,6,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145439 : Forces 14 118 14 [1,3,11,0,10,0,6,12,9,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105664 : Forces 14 118 13 [1,3,11,0,10,0,6,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step145436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145437⟩, True.intro⟩, step145438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105665 : Forces 14 118 13 [1,3,11,0,10,0,6,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61159 : Forces 14 118 12 [1,3,11,0,10,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105662⟩, True.intro⟩, step105663⟩, True.intro⟩, step105664⟩, True.intro⟩, True.intro⟩, step105665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61160 : Forces 14 118 12 [1,3,0,11,10,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step61161 : Forces 14 118 12 [1,3,0,0,10,11,6,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step61162 : Forces 14 118 12 [1,3,0,0,10,0,6,11,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step61163 : Forces 14 118 12 [1,3,0,0,10,0,6,0,9,8,11,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32494 : Forces 14 118 11 [1,3,0,0,10,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step61158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61159⟩, step61160⟩, True.intro⟩, step61161⟩, True.intro⟩, step61162⟩, True.intro⟩, True.intro⟩, step61163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61164 : Forces 14 118 12 [1,3,0,0,0,10,6,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step105666 : Forces 14 118 13 [1,3,11,0,0,10,6,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step145440 : Forces 14 118 14 [1,3,11,12,0,10,6,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step145441 : Forces 14 118 14 [1,3,11,12,13,10,6,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step145442 : Forces 14 118 14 [1,3,11,12,0,10,6,13,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145443 : Forces 14 118 14 [1,3,11,12,0,10,6,0,9,8,13,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step105667 : Forces 14 118 13 [1,3,11,12,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step145440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145441⟩, True.intro⟩, True.intro⟩, step145442⟩, True.intro⟩, True.intro⟩, step145443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145444 : Forces 14 118 14 [1,3,11,0,12,10,6,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145445 : Forces 14 118 14 [1,3,11,13,12,10,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step145446 : Forces 14 118 14 [1,3,11,0,12,10,6,13,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step145447 : Forces 14 118 14 [1,3,11,0,12,10,6,0,9,8,13,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step105668 : Forces 14 118 13 [1,3,11,0,12,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step145444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145446⟩, True.intro⟩, True.intro⟩, step145447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105669 : Forces 14 118 13 [1,3,11,0,0,10,6,12,9,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step105670 : Forces 14 118 13 [1,3,11,0,0,10,6,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61165 : Forces 14 118 12 [1,3,11,0,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105667⟩, step105668⟩, True.intro⟩, True.intro⟩, step105669⟩, True.intro⟩, True.intro⟩, step105670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105671 : Forces 14 118 13 [1,3,0,11,0,10,6,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105672 : Forces 14 118 13 [1,3,12,11,0,10,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105673 : Forces 14 118 13 [1,3,0,11,12,10,6,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145448 : Forces 14 118 14 [1,3,0,11,0,10,6,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145449 : Forces 14 118 14 [1,3,13,11,0,10,6,12,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step145450 : Forces 14 118 14 [1,3,0,11,13,10,6,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145451 : Forces 14 118 14 [1,3,0,11,0,10,6,12,9,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105674 : Forces 14 118 13 [1,3,0,11,0,10,6,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step145448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145449⟩, True.intro⟩, step145450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105675 : Forces 14 118 13 [1,3,0,11,0,10,6,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61166 : Forces 14 118 12 [1,3,0,11,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105672⟩, True.intro⟩, step105673⟩, True.intro⟩, True.intro⟩, step105674⟩, True.intro⟩, True.intro⟩, step105675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105676 : Forces 14 118 13 [1,3,0,0,11,10,6,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step105677 : Forces 14 118 13 [1,3,12,0,11,10,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105678 : Forces 14 118 13 [1,3,0,12,11,10,6,0,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105679 : Forces 14 118 13 [1,3,0,0,11,10,6,12,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105680 : Forces 14 118 13 [1,3,0,0,11,10,6,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61167 : Forces 14 118 12 [1,3,0,0,11,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105677⟩, step105678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105679⟩, True.intro⟩, True.intro⟩, step105680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61168 : Forces 14 118 12 [1,3,0,0,0,10,6,11,9,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step61169 : Forces 14 118 12 [1,3,0,0,0,10,6,0,9,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32495 : Forces 14 118 11 [1,3,0,0,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step61164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61165⟩, step61166⟩, step61167⟩, True.intro⟩, True.intro⟩, step61168⟩, True.intro⟩, True.intro⟩, step61169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61170 : Forces 14 118 12 [1,3,0,0,0,0,6,10,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step61171 : Forces 14 118 12 [1,3,11,0,0,0,6,10,9,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xd9ab50b5a489e58841842082102),(2857,p 0x6962108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step105681 : Forces 14 118 13 [1,3,0,11,0,0,6,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105682 : Forces 14 118 13 [1,3,12,11,0,0,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step105683 : Forces 14 118 13 [1,3,0,11,12,0,6,10,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105684 : Forces 14 118 13 [1,3,0,11,0,12,6,10,9,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692239482c518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step105685 : Forces 14 118 13 [1,3,0,11,0,0,6,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step61172 : Forces 14 118 12 [1,3,0,11,0,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105682⟩, True.intro⟩, step105683⟩, step105684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105686 : Forces 14 118 13 [1,3,0,0,11,0,6,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105687 : Forces 14 118 13 [1,3,12,0,11,0,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step105688 : Forces 14 118 13 [1,3,0,12,11,0,6,10,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105689 : Forces 14 118 13 [1,3,0,0,11,12,6,10,9,8,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step105690 : Forces 14 118 13 [1,3,0,0,11,0,6,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step61173 : Forces 14 118 12 [1,3,0,0,11,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step105686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105687⟩, step105688⟩, True.intro⟩, step105689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61174 : Forces 14 118 12 [1,3,0,0,0,11,6,10,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step61175 : Forces 14 118 12 [1,3,0,0,0,0,6,10,9,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32496 : Forces 14 118 11 [1,3,0,0,0,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step61170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61171⟩, step61172⟩, step61173⟩, step61174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32497 : Forces 14 118 11 [1,3,0,0,0,0,6,0,9,8,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17470 : Forces 14 118 10 [1,3,0,0,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step32491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32492⟩, step32493⟩, step32494⟩, step32495⟩, True.intro⟩, step32496⟩, True.intro⟩, True.intro⟩, step32497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17471 : Forces 14 118 10 [1,3,0,0,0,0,6,0,0,8,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step17472 : Forces 14 118 10 [1,3,0,0,0,0,6,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step17473 : Forces 14 118 10 [1,3,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
