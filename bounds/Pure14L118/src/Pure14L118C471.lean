import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32421 : Forces 14 118 11 [1,3,0,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60894 : Forces 14 118 12 [1,3,10,0,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step60895 : Forces 14 118 12 [1,3,10,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step105124 : Forces 14 118 13 [1,3,10,0,9,11,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step105125 : Forces 14 118 13 [1,3,10,12,9,11,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step105126 : Forces 14 118 13 [1,3,10,0,9,11,6,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step105127 : Forces 14 118 13 [1,3,10,0,9,11,6,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105128 : Forces 14 118 13 [1,3,10,0,9,11,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60896 : Forces 14 118 12 [1,3,10,0,9,11,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105126⟩, True.intro⟩, step105127⟩, step105128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105129 : Forces 14 118 13 [1,3,10,0,9,0,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step105130 : Forces 14 118 13 [1,3,10,12,9,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step105131 : Forces 14 118 13 [1,3,10,0,9,12,6,11,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step176595 : Forces 14 118 16 [1,3,10,0,9,0,6,11,8,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176596 : Forces 14 118 16 [1,3,10,15,9,0,6,11,8,12,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step182518 : Forces 14 118 17 [1,3,10,0,9,15,6,11,8,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182519 : Forces 14 118 17 [1,3,10,16,9,15,6,11,8,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step182520 : Forces 14 118 17 [1,3,10,0,9,15,6,11,8,12,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176597 : Forces 14 118 16 [1,3,10,0,9,15,6,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step182518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176598 : Forces 14 118 16 [1,3,10,0,9,0,6,11,8,12,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166324 : Forces 14 118 15 [1,3,10,0,9,0,6,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step176595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176596⟩, True.intro⟩, step176597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145030 : Forces 14 118 14 [1,3,10,0,9,0,6,11,8,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166324
  decide +kernel

theorem step105132 : Forces 14 118 13 [1,3,10,0,9,0,6,11,8,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145030
  decide +kernel

theorem step105133 : Forces 14 118 13 [1,3,10,0,9,0,6,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60897 : Forces 14 118 12 [1,3,10,0,9,0,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105130⟩, True.intro⟩, step105131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105132⟩, step105133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105134 : Forces 14 118 13 [1,3,10,0,9,0,6,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105135 : Forces 14 118 13 [1,3,10,12,9,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a0e4473143188)] ?_
  decide +kernel

theorem step176599 : Forces 14 118 16 [1,3,10,0,9,12,6,0,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step182521 : Forces 14 118 17 [1,3,10,15,9,12,6,0,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182522 : Forces 14 118 17 [1,3,10,15,9,12,6,16,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step182523 : Forces 14 118 17 [1,3,10,15,9,12,6,0,8,11,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176600 : Forces 14 118 16 [1,3,10,15,9,12,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182522⟩, True.intro⟩, True.intro⟩, step182523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176601 : Forces 14 118 16 [1,3,10,0,9,12,6,15,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step182524 : Forces 14 118 17 [1,3,10,0,9,12,6,0,8,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182525 : Forces 14 118 17 [1,3,10,16,9,12,6,0,8,11,15,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step182526 : Forces 14 118 17 [1,3,10,0,9,12,6,16,8,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176602 : Forces 14 118 16 [1,3,10,0,9,12,6,0,8,11,15,5,2] [] Required := by
  refine splitGap ?_ step182524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166325 : Forces 14 118 15 [1,3,10,0,9,12,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176601⟩, True.intro⟩, True.intro⟩, step176602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145031 : Forces 14 118 14 [1,3,10,0,9,12,6,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166325
  decide +kernel

theorem step105136 : Forces 14 118 13 [1,3,10,0,9,12,6,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145031
  decide +kernel

theorem step176603 : Forces 14 118 16 [1,3,10,0,9,0,6,12,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176604 : Forces 14 118 16 [1,3,10,15,9,0,6,12,8,11,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step182527 : Forces 14 118 17 [1,3,10,0,9,15,6,12,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182528 : Forces 14 118 17 [1,3,10,16,9,15,6,12,8,11,0,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step182529 : Forces 14 118 17 [1,3,10,0,9,15,6,12,8,11,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176605 : Forces 14 118 16 [1,3,10,0,9,15,6,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176606 : Forces 14 118 16 [1,3,10,0,9,0,6,12,8,11,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166326 : Forces 14 118 15 [1,3,10,0,9,0,6,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176604⟩, True.intro⟩, step176605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145032 : Forces 14 118 14 [1,3,10,0,9,0,6,12,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166326
  decide +kernel

theorem step105137 : Forces 14 118 13 [1,3,10,0,9,0,6,12,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145032
  decide +kernel

theorem step105138 : Forces 14 118 13 [1,3,10,0,9,0,6,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60898 : Forces 14 118 12 [1,3,10,0,9,0,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105135⟩, True.intro⟩, step105136⟩, True.intro⟩, step105137⟩, True.intro⟩, True.intro⟩, step105138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60899 : Forces 14 118 12 [1,3,10,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32422 : Forces 14 118 11 [1,3,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60895⟩, True.intro⟩, step60896⟩, True.intro⟩, step60897⟩, True.intro⟩, step60898⟩, step60899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60900 : Forces 14 118 12 [1,3,0,10,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60901 : Forces 14 118 12 [1,3,11,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step105139 : Forces 14 118 13 [1,3,0,10,9,11,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step105140 : Forces 14 118 13 [1,3,12,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step105141 : Forces 14 118 13 [1,3,0,10,9,11,6,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step105142 : Forces 14 118 13 [1,3,0,10,9,11,6,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105143 : Forces 14 118 13 [1,3,0,10,9,11,6,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60902 : Forces 14 118 12 [1,3,0,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105141⟩, True.intro⟩, step105142⟩, step105143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60903 : Forces 14 118 12 [1,3,0,10,9,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step60904 : Forces 14 118 12 [1,3,0,10,9,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step105144 : Forces 14 118 13 [1,3,0,10,9,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105145 : Forces 14 118 13 [1,3,12,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step105146 : Forces 14 118 13 [1,3,0,10,9,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105147 : Forces 14 118 13 [1,3,0,10,9,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step105148 : Forces 14 118 13 [1,3,0,10,9,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60905 : Forces 14 118 12 [1,3,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step105144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105145⟩, True.intro⟩, True.intro⟩, step105146⟩, True.intro⟩, step105147⟩, True.intro⟩, step105148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32423 : Forces 14 118 11 [1,3,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60901⟩, True.intro⟩, True.intro⟩, step60902⟩, True.intro⟩, step60903⟩, True.intro⟩, step60904⟩, step60905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60906 : Forces 14 118 12 [1,3,0,0,9,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step105149 : Forces 14 118 13 [1,3,11,0,9,10,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step105150 : Forces 14 118 13 [1,3,11,12,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step105151 : Forces 14 118 13 [1,3,11,0,9,10,6,12,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step145033 : Forces 14 118 14 [1,3,11,0,9,10,6,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145034 : Forces 14 118 14 [1,3,11,13,9,10,6,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step145035 : Forces 14 118 14 [1,3,11,0,9,10,6,13,8,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step145036 : Forces 14 118 14 [1,3,11,0,9,10,6,0,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105152 : Forces 14 118 13 [1,3,11,0,9,10,6,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145035⟩, True.intro⟩, True.intro⟩, step145036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105153 : Forces 14 118 13 [1,3,11,0,9,10,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60907 : Forces 14 118 12 [1,3,11,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105151⟩, True.intro⟩, step105152⟩, step105153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105154 : Forces 14 118 13 [1,3,0,11,9,10,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step105155 : Forces 14 118 13 [1,3,12,11,9,10,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105156 : Forces 14 118 13 [1,3,0,11,9,10,6,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step105157 : Forces 14 118 13 [1,3,0,11,9,10,6,0,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step105158 : Forces 14 118 13 [1,3,0,11,9,10,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60908 : Forces 14 118 12 [1,3,0,11,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105156⟩, True.intro⟩, step105157⟩, step105158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60909 : Forces 14 118 12 [1,3,0,0,9,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step60910 : Forces 14 118 12 [1,3,0,0,9,10,6,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step60911 : Forces 14 118 12 [1,3,0,0,9,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32424 : Forces 14 118 11 [1,3,0,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60907⟩, step60908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60909⟩, True.intro⟩, step60910⟩, step60911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60912 : Forces 14 118 12 [1,3,0,0,9,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step105159 : Forces 14 118 13 [1,3,11,0,9,0,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step105160 : Forces 14 118 13 [1,3,11,12,9,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x36d96a48a520528e4c83143988),(667,p 0x36d96a48a520528e4473143188),(1000,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step105161 : Forces 14 118 13 [1,3,11,0,9,12,6,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step145037 : Forces 14 118 14 [1,3,11,0,9,0,6,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step145038 : Forces 14 118 14 [1,3,11,13,9,0,6,10,8,12,0,5,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step145039 : Forces 14 118 14 [1,3,11,0,9,13,6,10,8,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step145040 : Forces 14 118 14 [1,3,11,0,9,0,6,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105162 : Forces 14 118 13 [1,3,11,0,9,0,6,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145038⟩, True.intro⟩, step145039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105163 : Forces 14 118 13 [1,3,11,0,9,0,6,10,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step60913 : Forces 14 118 12 [1,3,11,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105160⟩, True.intro⟩, step105161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105162⟩, step105163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105164 : Forces 14 118 13 [1,3,0,11,9,0,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step105165 : Forces 14 118 13 [1,3,12,11,9,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step105166 : Forces 14 118 13 [1,3,0,11,9,12,6,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105167 : Forces 14 118 13 [1,3,0,11,9,0,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step145041 : Forces 14 118 14 [1,3,0,11,9,0,6,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145042 : Forces 14 118 14 [1,3,13,11,9,0,6,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145043 : Forces 14 118 14 [1,3,0,11,9,13,6,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step145044 : Forces 14 118 14 [1,3,0,11,9,0,6,10,8,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step105168 : Forces 14 118 13 [1,3,0,11,9,0,6,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step145041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145042⟩, True.intro⟩, True.intro⟩, step145043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60914 : Forces 14 118 12 [1,3,0,11,9,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105165⟩, True.intro⟩, True.intro⟩, step105166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105167⟩, step105168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105169 : Forces 14 118 13 [1,3,0,0,9,11,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step105170 : Forces 14 118 13 [1,3,12,0,9,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145045 : Forces 14 118 14 [1,3,0,12,9,11,6,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145046 : Forces 14 118 14 [1,3,13,12,9,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145047 : Forces 14 118 14 [1,3,0,12,9,11,6,10,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145048 : Forces 14 118 14 [1,3,0,12,9,11,6,10,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105171 : Forces 14 118 13 [1,3,0,12,9,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145047⟩, step145048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105172 : Forces 14 118 13 [1,3,0,0,9,11,6,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105173 : Forces 14 118 13 [1,3,0,0,9,11,6,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60915 : Forces 14 118 12 [1,3,0,0,9,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105170⟩, step105171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105172⟩, step105173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105174 : Forces 14 118 13 [1,3,0,0,9,0,6,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105175 : Forces 14 118 13 [1,3,12,0,9,0,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step105176 : Forces 14 118 13 [1,3,0,12,9,0,6,10,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105177 : Forces 14 118 13 [1,3,0,0,9,12,6,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105178 : Forces 14 118 13 [1,3,0,0,9,0,6,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60916 : Forces 14 118 12 [1,3,0,0,9,0,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105175⟩, step105176⟩, True.intro⟩, step105177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60917 : Forces 14 118 12 [1,3,0,0,9,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32425 : Forces 14 118 11 [1,3,0,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60913⟩, step60914⟩, True.intro⟩, step60915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60916⟩, step60917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60918 : Forces 14 118 12 [1,3,0,0,9,0,6,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step105179 : Forces 14 118 13 [1,3,11,0,9,0,6,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105180 : Forces 14 118 13 [1,3,11,12,9,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step105181 : Forces 14 118 13 [1,3,11,0,9,12,6,0,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105182 : Forces 14 118 13 [1,3,11,0,9,0,6,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105183 : Forces 14 118 13 [1,3,11,0,9,0,6,0,8,10,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step60919 : Forces 14 118 12 [1,3,11,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105180⟩, True.intro⟩, step105181⟩, True.intro⟩, step105182⟩, True.intro⟩, True.intro⟩, step105183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60920 : Forces 14 118 12 [1,3,0,11,9,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step105184 : Forces 14 118 13 [1,3,0,0,9,11,6,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step145049 : Forces 14 118 14 [1,3,12,0,9,11,6,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145050 : Forces 14 118 14 [1,3,12,13,9,11,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step166327 : Forces 14 118 15 [1,3,12,0,9,11,6,13,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166328 : Forces 14 118 15 [1,3,12,14,9,11,6,13,8,10,0,5,2] [] Required := by
  refine collision 1 5 5 9 38 ?_
  decide +kernel

theorem step166329 : Forces 14 118 15 [1,3,12,0,9,11,6,13,8,10,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step145051 : Forces 14 118 14 [1,3,12,0,9,11,6,13,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step166327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145052 : Forces 14 118 14 [1,3,12,0,9,11,6,0,8,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105185 : Forces 14 118 13 [1,3,12,0,9,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step145049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145051⟩, True.intro⟩, True.intro⟩, step145052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105186 : Forces 14 118 13 [1,3,0,12,9,11,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105187 : Forces 14 118 13 [1,3,0,0,9,11,6,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105188 : Forces 14 118 13 [1,3,0,0,9,11,6,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60921 : Forces 14 118 12 [1,3,0,0,9,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105185⟩, step105186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105187⟩, True.intro⟩, True.intro⟩, step105188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105189 : Forces 14 118 13 [1,3,0,0,9,0,6,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step145053 : Forces 14 118 14 [1,3,12,0,9,0,6,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step145054 : Forces 14 118 14 [1,3,12,13,9,0,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step145055 : Forces 14 118 14 [1,3,12,0,9,13,6,11,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step145056 : Forces 14 118 14 [1,3,12,0,9,0,6,11,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step105190 : Forces 14 118 13 [1,3,12,0,9,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step145053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145054⟩, True.intro⟩, step145055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105191 : Forces 14 118 13 [1,3,0,12,9,0,6,11,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105192 : Forces 14 118 13 [1,3,0,0,9,12,6,11,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105193 : Forces 14 118 13 [1,3,0,0,9,0,6,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60922 : Forces 14 118 12 [1,3,0,0,9,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105190⟩, step105191⟩, True.intro⟩, step105192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60923 : Forces 14 118 12 [1,3,0,0,9,0,6,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32426 : Forces 14 118 11 [1,3,0,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step60918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60919⟩, step60920⟩, True.intro⟩, step60921⟩, True.intro⟩, step60922⟩, True.intro⟩, True.intro⟩, step60923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60924 : Forces 14 118 12 [1,3,0,0,9,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60925 : Forces 14 118 12 [1,3,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step105194 : Forces 14 118 13 [1,3,0,11,9,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105195 : Forces 14 118 13 [1,3,12,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step145057 : Forces 14 118 14 [1,3,0,11,9,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145058 : Forces 14 118 14 [1,3,13,11,9,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step145059 : Forces 14 118 14 [1,3,0,11,9,12,6,13,8,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step145060 : Forces 14 118 14 [1,3,0,11,9,12,6,0,8,13,10,5,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step105196 : Forces 14 118 13 [1,3,0,11,9,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step145057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145059⟩, True.intro⟩, step145060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105197 : Forces 14 118 13 [1,3,0,11,9,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step105198 : Forces 14 118 13 [1,3,0,11,9,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step60926 : Forces 14 118 12 [1,3,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step105194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105195⟩, True.intro⟩, True.intro⟩, step105196⟩, True.intro⟩, step105197⟩, True.intro⟩, step105198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60927 : Forces 14 118 12 [1,3,0,0,9,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60928 : Forces 14 118 12 [1,3,0,0,9,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step60929 : Forces 14 118 12 [1,3,0,0,9,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32427 : Forces 14 118 11 [1,3,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step60924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60925⟩, step60926⟩, True.intro⟩, step60927⟩, True.intro⟩, step60928⟩, True.intro⟩, step60929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17459 : Forces 14 118 10 [1,3,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32422⟩, step32423⟩, True.intro⟩, step32424⟩, True.intro⟩, step32425⟩, True.intro⟩, step32426⟩, step32427⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
