import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24789 : Forces 14 118 11 [1,6,9,0,4,0,0,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step24790 : Forces 14 118 11 [1,6,9,10,4,0,0,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step45942 : Forces 14 118 12 [1,6,9,0,4,10,0,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step45943 : Forces 14 118 12 [1,6,9,11,4,10,0,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step84522 : Forces 14 118 13 [1,6,9,0,4,10,11,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84523 : Forces 14 118 13 [1,6,9,12,4,10,11,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step131831 : Forces 14 118 14 [1,6,9,0,4,10,11,12,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131832 : Forces 14 118 14 [1,6,9,13,4,10,11,12,0,8,0,2,3] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step131833 : Forces 14 118 14 [1,6,9,0,4,10,11,12,13,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131834 : Forces 14 118 14 [1,6,9,0,4,10,11,12,0,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84524 : Forces 14 118 13 [1,6,9,0,4,10,11,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131833⟩, True.intro⟩, step131834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131835 : Forces 14 118 14 [1,6,9,0,4,10,11,0,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131836 : Forces 14 118 14 [1,6,9,13,4,10,11,0,12,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step131837 : Forces 14 118 14 [1,6,9,0,4,10,11,13,12,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step131838 : Forces 14 118 14 [1,6,9,0,4,10,11,0,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84525 : Forces 14 118 13 [1,6,9,0,4,10,11,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131837⟩, True.intro⟩, True.intro⟩, step131838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84526 : Forces 14 118 13 [1,6,9,0,4,10,11,0,0,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45944 : Forces 14 118 12 [1,6,9,0,4,10,11,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84524⟩, step84525⟩, True.intro⟩, step84526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84527 : Forces 14 118 13 [1,6,9,0,4,10,0,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84528 : Forces 14 118 13 [1,6,9,12,4,10,0,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step131839 : Forces 14 118 14 [1,6,9,0,4,10,12,11,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131840 : Forces 14 118 14 [1,6,9,13,4,10,12,11,0,8,0,2,3] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step184838 : Forces 14 118 18 [1,6,9,0,4,10,12,11,13,8,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184839 : Forces 14 118 18 [1,6,9,17,4,10,12,11,13,8,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step184840 : Forces 14 118 18 [1,6,9,0,4,10,12,11,13,8,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180552 : Forces 14 118 17 [1,6,9,0,4,10,12,11,13,8,0,2,3] [] Required := by
  refine splitGap ?_ step184838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173439 : Forces 14 118 16 [1,6,9,0,4,10,12,11,13,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180552
  decide +kernel

theorem step160162 : Forces 14 118 15 [1,6,9,0,4,10,12,11,13,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173439
  decide +kernel

theorem step131841 : Forces 14 118 14 [1,6,9,0,4,10,12,11,13,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160162
  decide +kernel

theorem step131842 : Forces 14 118 14 [1,6,9,0,4,10,12,11,0,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84529 : Forces 14 118 13 [1,6,9,0,4,10,12,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131841⟩, True.intro⟩, step131842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131843 : Forces 14 118 14 [1,6,9,0,4,10,0,11,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131844 : Forces 14 118 14 [1,6,9,13,4,10,0,11,12,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step131845 : Forces 14 118 14 [1,6,9,0,4,10,13,11,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step131846 : Forces 14 118 14 [1,6,9,0,4,10,0,11,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84530 : Forces 14 118 13 [1,6,9,0,4,10,0,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131844⟩, True.intro⟩, True.intro⟩, step131845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84531 : Forces 14 118 13 [1,6,9,0,4,10,0,11,0,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45945 : Forces 14 118 12 [1,6,9,0,4,10,0,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84528⟩, True.intro⟩, True.intro⟩, step84529⟩, True.intro⟩, step84530⟩, True.intro⟩, step84531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84532 : Forces 14 118 13 [1,6,9,0,4,10,0,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step84533 : Forces 14 118 13 [1,6,9,12,4,10,0,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step131847 : Forces 14 118 14 [1,6,9,0,4,10,12,0,11,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131848 : Forces 14 118 14 [1,6,9,13,4,10,12,0,11,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step184841 : Forces 14 118 18 [1,6,9,0,4,10,12,13,11,8,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184842 : Forces 14 118 18 [1,6,9,17,4,10,12,13,11,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step184843 : Forces 14 118 18 [1,6,9,0,4,10,12,13,11,8,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180553 : Forces 14 118 17 [1,6,9,0,4,10,12,13,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step184841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173440 : Forces 14 118 16 [1,6,9,0,4,10,12,13,11,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180553
  decide +kernel

theorem step160163 : Forces 14 118 15 [1,6,9,0,4,10,12,13,11,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173440
  decide +kernel

theorem step131849 : Forces 14 118 14 [1,6,9,0,4,10,12,13,11,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160163
  decide +kernel

theorem step131850 : Forces 14 118 14 [1,6,9,0,4,10,12,0,11,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84534 : Forces 14 118 13 [1,6,9,0,4,10,12,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step131847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131849⟩, True.intro⟩, True.intro⟩, step131850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131851 : Forces 14 118 14 [1,6,9,0,4,10,0,12,11,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131852 : Forces 14 118 14 [1,6,9,13,4,10,0,12,11,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step131853 : Forces 14 118 14 [1,6,9,0,4,10,13,12,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step131854 : Forces 14 118 14 [1,6,9,0,4,10,0,12,11,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84535 : Forces 14 118 13 [1,6,9,0,4,10,0,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step131851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131852⟩, True.intro⟩, True.intro⟩, step131853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84536 : Forces 14 118 13 [1,6,9,0,4,10,0,0,11,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45946 : Forces 14 118 12 [1,6,9,0,4,10,0,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step84532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84533⟩, True.intro⟩, True.intro⟩, step84534⟩, step84535⟩, True.intro⟩, True.intro⟩, step84536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45947 : Forces 14 118 12 [1,6,9,0,4,10,0,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24791 : Forces 14 118 11 [1,6,9,0,4,10,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45943⟩, True.intro⟩, True.intro⟩, step45944⟩, step45945⟩, step45946⟩, True.intro⟩, step45947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45948 : Forces 14 118 12 [1,6,9,0,4,0,10,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step45949 : Forces 14 118 12 [1,6,9,11,4,0,10,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45950 : Forces 14 118 12 [1,6,9,0,4,11,10,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84537 : Forces 14 118 13 [1,6,9,0,4,0,10,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84538 : Forces 14 118 13 [1,6,9,12,4,0,10,11,0,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step84539 : Forces 14 118 13 [1,6,9,0,4,12,10,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131855 : Forces 14 118 14 [1,6,9,0,4,0,10,11,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131856 : Forces 14 118 14 [1,6,9,13,4,0,10,11,12,8,0,2,3] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step131857 : Forces 14 118 14 [1,6,9,0,4,13,10,11,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step131858 : Forces 14 118 14 [1,6,9,0,4,0,10,11,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84540 : Forces 14 118 13 [1,6,9,0,4,0,10,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131856⟩, True.intro⟩, step131857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84541 : Forces 14 118 13 [1,6,9,0,4,0,10,11,0,8,12,2,3] [] Required := by
  refine priced 9999 [(526,p 0x6cb4a0524e44831468a41852082902),(1053,p 0x2a4a503c63142908),(1579,p 0x4a523463142908)] ?_
  decide +kernel

theorem step45951 : Forces 14 118 12 [1,6,9,0,4,0,10,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84538⟩, True.intro⟩, step84539⟩, True.intro⟩, True.intro⟩, step84540⟩, True.intro⟩, step84541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84542 : Forces 14 118 13 [1,6,9,0,4,0,10,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84543 : Forces 14 118 13 [1,6,9,12,4,0,10,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84544 : Forces 14 118 13 [1,6,9,0,4,12,10,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step84545 : Forces 14 118 13 [1,6,9,0,4,0,10,12,11,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step84546 : Forces 14 118 13 [1,6,9,0,4,0,10,0,11,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step45952 : Forces 14 118 12 [1,6,9,0,4,0,10,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step84542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84543⟩, True.intro⟩, step84544⟩, True.intro⟩, step84545⟩, True.intro⟩, True.intro⟩, step84546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45953 : Forces 14 118 12 [1,6,9,0,4,0,10,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24792 : Forces 14 118 11 [1,6,9,0,4,0,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45949⟩, True.intro⟩, step45950⟩, True.intro⟩, step45951⟩, step45952⟩, True.intro⟩, step45953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45954 : Forces 14 118 12 [1,6,9,0,4,0,0,10,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45955 : Forces 14 118 12 [1,6,9,11,4,0,0,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45956 : Forces 14 118 12 [1,6,9,0,4,11,0,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84547 : Forces 14 118 13 [1,6,9,0,4,0,11,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84548 : Forces 14 118 13 [1,6,9,12,4,0,11,10,0,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step84549 : Forces 14 118 13 [1,6,9,0,4,12,11,10,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131859 : Forces 14 118 14 [1,6,9,0,4,0,11,10,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131860 : Forces 14 118 14 [1,6,9,13,4,0,11,10,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step160164 : Forces 14 118 15 [1,6,9,0,4,13,11,10,12,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160165 : Forces 14 118 15 [1,6,9,14,4,13,11,10,12,8,0,2,3] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step160166 : Forces 14 118 15 [1,6,9,0,4,13,11,10,12,8,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step131861 : Forces 14 118 14 [1,6,9,0,4,13,11,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step160164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131862 : Forces 14 118 14 [1,6,9,0,4,0,11,10,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84550 : Forces 14 118 13 [1,6,9,0,4,0,11,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131860⟩, True.intro⟩, step131861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84551 : Forces 14 118 13 [1,6,9,0,4,0,11,10,0,8,12,2,3] [] Required := by
  refine priced 9999 [(526,p 0x6cb4a0524e44831468a41852082902),(1053,p 0x2a4a503c63142908),(1579,p 0x4a523463142908)] ?_
  decide +kernel

theorem step45957 : Forces 14 118 12 [1,6,9,0,4,0,11,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84548⟩, True.intro⟩, step84549⟩, True.intro⟩, True.intro⟩, step84550⟩, True.intro⟩, step84551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84552 : Forces 14 118 13 [1,6,9,0,4,0,0,10,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84553 : Forces 14 118 13 [1,6,9,12,4,0,0,10,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step84554 : Forces 14 118 13 [1,6,9,0,4,12,0,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step84555 : Forces 14 118 13 [1,6,9,0,4,0,12,10,11,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step84556 : Forces 14 118 13 [1,6,9,0,4,0,0,10,11,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x154c831478c41852082902),(2,p 0x1344731468841842082102),(2,p 0x113c63142108)] ?_
  decide +kernel

theorem step45958 : Forces 14 118 12 [1,6,9,0,4,0,0,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step84552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84553⟩, True.intro⟩, step84554⟩, step84555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45959 : Forces 14 118 12 [1,6,9,0,4,0,0,10,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24793 : Forces 14 118 11 [1,6,9,0,4,0,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45955⟩, True.intro⟩, step45956⟩, step45957⟩, True.intro⟩, step45958⟩, True.intro⟩, step45959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45960 : Forces 14 118 12 [1,6,9,0,4,0,0,0,10,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step45961 : Forces 14 118 12 [1,6,9,11,4,0,0,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45962 : Forces 14 118 12 [1,6,9,0,4,11,0,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step45963 : Forces 14 118 12 [1,6,9,0,4,0,11,0,10,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step45964 : Forces 14 118 12 [1,6,9,0,4,0,0,11,10,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step45965 : Forces 14 118 12 [1,6,9,0,4,0,0,0,10,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24794 : Forces 14 118 11 [1,6,9,0,4,0,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step45960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45961⟩, True.intro⟩, step45962⟩, step45963⟩, step45964⟩, True.intro⟩, True.intro⟩, step45965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24795 : Forces 14 118 11 [1,6,9,0,4,0,0,0,0,8,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13168 : Forces 14 118 10 [1,6,9,0,4,0,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step24789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24790⟩, True.intro⟩, step24791⟩, step24792⟩, step24793⟩, step24794⟩, True.intro⟩, step24795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13169 : Forces 14 118 10 [1,6,0,9,4,0,0,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0xd9ab51b5d54c8314418834518828c2),(334,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2)] ?_
  decide +kernel

theorem step24796 : Forces 14 118 11 [1,6,0,0,4,9,0,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step45966 : Forces 14 118 12 [1,6,10,0,4,9,0,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step45967 : Forces 14 118 12 [1,6,10,11,4,9,0,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step84557 : Forces 14 118 13 [1,6,10,0,4,9,11,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84558 : Forces 14 118 13 [1,6,10,12,4,9,11,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step160167 : Forces 14 118 15 [1,6,10,0,4,9,11,12,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160168 : Forces 14 118 15 [1,6,10,14,4,9,11,12,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step173441 : Forces 14 118 16 [1,6,10,0,4,9,11,12,14,8,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173442 : Forces 14 118 16 [1,6,10,15,4,9,11,12,14,8,0,2,3] [] Required := by
  refine collision 0 6 6 10 45 ?_
  decide +kernel

theorem step173443 : Forces 14 118 16 [1,6,10,0,4,9,11,12,14,8,15,2,3] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step160169 : Forces 14 118 15 [1,6,10,0,4,9,11,12,14,8,0,2,3] [] Required := by
  refine splitGap ?_ step173441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160170 : Forces 14 118 15 [1,6,10,0,4,9,11,12,0,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131863 : Forces 14 118 14 [1,6,10,0,4,9,11,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160169⟩, True.intro⟩, step160170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84559 : Forces 14 118 13 [1,6,10,0,4,9,11,12,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131863
  decide +kernel

theorem step84560 : Forces 14 118 13 [1,6,10,0,4,9,11,0,12,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step84561 : Forces 14 118 13 [1,6,10,0,4,9,11,0,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45968 : Forces 14 118 12 [1,6,10,0,4,9,11,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84559⟩, step84560⟩, True.intro⟩, step84561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84562 : Forces 14 118 13 [1,6,10,0,4,9,0,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84563 : Forces 14 118 13 [1,6,10,12,4,9,0,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step160171 : Forces 14 118 15 [1,6,10,0,4,9,12,11,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160172 : Forces 14 118 15 [1,6,10,14,4,9,12,11,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step160173 : Forces 14 118 15 [1,6,10,0,4,9,12,11,14,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step160174 : Forces 14 118 15 [1,6,10,0,4,9,12,11,0,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131864 : Forces 14 118 14 [1,6,10,0,4,9,12,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160173⟩, True.intro⟩, step160174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84564 : Forces 14 118 13 [1,6,10,0,4,9,12,11,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131864
  decide +kernel

theorem step160175 : Forces 14 118 15 [1,6,10,0,4,9,0,11,12,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step160176 : Forces 14 118 15 [1,6,10,14,4,9,0,11,12,8,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step160177 : Forces 14 118 15 [1,6,10,0,4,9,14,11,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step160178 : Forces 14 118 15 [1,6,10,0,4,9,0,11,12,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131865 : Forces 14 118 14 [1,6,10,0,4,9,0,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step160175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160176⟩, True.intro⟩, True.intro⟩, step160177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84565 : Forces 14 118 13 [1,6,10,0,4,9,0,11,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131865
  decide +kernel

theorem step84566 : Forces 14 118 13 [1,6,10,0,4,9,0,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45969 : Forces 14 118 12 [1,6,10,0,4,9,0,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84563⟩, True.intro⟩, True.intro⟩, step84564⟩, True.intro⟩, step84565⟩, True.intro⟩, step84566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84567 : Forces 14 118 13 [1,6,10,0,4,9,0,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step84568 : Forces 14 118 13 [1,6,10,12,4,9,0,0,11,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step160179 : Forces 14 118 15 [1,6,10,0,4,9,12,0,11,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160180 : Forces 14 118 15 [1,6,10,14,4,9,12,0,11,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step160181 : Forces 14 118 15 [1,6,10,0,4,9,12,14,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step160182 : Forces 14 118 15 [1,6,10,0,4,9,12,0,11,8,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step131866 : Forces 14 118 14 [1,6,10,0,4,9,12,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step160179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160181⟩, True.intro⟩, True.intro⟩, step160182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84569 : Forces 14 118 13 [1,6,10,0,4,9,12,0,11,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131866
  decide +kernel

theorem step84570 : Forces 14 118 13 [1,6,10,0,4,9,0,12,11,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84571 : Forces 14 118 13 [1,6,10,0,4,9,0,0,11,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45970 : Forces 14 118 12 [1,6,10,0,4,9,0,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step84567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84568⟩, True.intro⟩, True.intro⟩, step84569⟩, step84570⟩, True.intro⟩, True.intro⟩, step84571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45971 : Forces 14 118 12 [1,6,10,0,4,9,0,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24797 : Forces 14 118 11 [1,6,10,0,4,9,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45967⟩, True.intro⟩, True.intro⟩, step45968⟩, step45969⟩, step45970⟩, True.intro⟩, step45971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24798 : Forces 14 118 11 [1,6,0,10,4,9,0,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step45972 : Forces 14 118 12 [1,6,0,0,4,9,10,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step84572 : Forces 14 118 13 [1,6,11,0,4,9,10,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84573 : Forces 14 118 13 [1,6,11,12,4,9,10,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step160183 : Forces 14 118 15 [1,6,11,0,4,9,10,12,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160184 : Forces 14 118 15 [1,6,11,14,4,9,10,12,0,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step160185 : Forces 14 118 15 [1,6,11,0,4,9,10,12,14,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step160186 : Forces 14 118 15 [1,6,11,0,4,9,10,12,0,8,14,2,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step131867 : Forces 14 118 14 [1,6,11,0,4,9,10,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160185⟩, True.intro⟩, step160186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84574 : Forces 14 118 13 [1,6,11,0,4,9,10,12,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131867
  decide +kernel

theorem step84575 : Forces 14 118 13 [1,6,11,0,4,9,10,0,12,8,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x1b356a1ab495290712830841478c41852082902),(540,p 0x3662d44c841c2908),(1081,p 0x4210)] ?_
  decide +kernel

theorem step84576 : Forces 14 118 13 [1,6,11,0,4,9,10,0,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45973 : Forces 14 118 12 [1,6,11,0,4,9,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84574⟩, step84575⟩, True.intro⟩, step84576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45974 : Forces 14 118 12 [1,6,0,11,4,9,10,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x366ad46d72907128308414420834518828c2),(334,p 0x1b356a36b948389418420a34518828c2),(333,p 0x1b356a36a928388418420a34518828c2),(167,p 0xc5ac4210)] ?_
  decide +kernel

theorem step84577 : Forces 14 118 13 [1,6,0,0,4,9,10,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84578 : Forces 14 118 13 [1,6,12,0,4,9,10,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step84579 : Forces 14 118 13 [1,6,0,12,4,9,10,11,0,8,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84580 : Forces 14 118 13 [1,6,0,0,4,9,10,11,12,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step84581 : Forces 14 118 13 [1,6,0,0,4,9,10,11,0,8,12,2,3] [] Required := by
  refine priced 10002 [(370,p 0x1b2d2814938f2c518828c2),(371,p 0x1b292812938d2c518828c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step45975 : Forces 14 118 12 [1,6,0,0,4,9,10,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84578⟩, step84579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84580⟩, True.intro⟩, step84581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45976 : Forces 14 118 12 [1,6,0,0,4,9,10,0,11,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step45977 : Forces 14 118 12 [1,6,0,0,4,9,10,0,0,8,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24799 : Forces 14 118 11 [1,6,0,0,4,9,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45973⟩, step45974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45975⟩, step45976⟩, True.intro⟩, step45977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45978 : Forces 14 118 12 [1,6,0,0,4,9,0,10,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84582 : Forces 14 118 13 [1,6,11,0,4,9,0,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84583 : Forces 14 118 13 [1,6,11,12,4,9,0,10,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step160187 : Forces 14 118 15 [1,6,11,0,4,9,12,10,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160188 : Forces 14 118 15 [1,6,11,14,4,9,12,10,0,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step160189 : Forces 14 118 15 [1,6,11,0,4,9,12,10,14,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step160190 : Forces 14 118 15 [1,6,11,0,4,9,12,10,0,8,14,2,3] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step131868 : Forces 14 118 14 [1,6,11,0,4,9,12,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160189⟩, True.intro⟩, step160190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84584 : Forces 14 118 13 [1,6,11,0,4,9,12,10,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131868
  decide +kernel

theorem step84585 : Forces 14 118 13 [1,6,11,0,4,9,0,10,12,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84586 : Forces 14 118 13 [1,6,11,0,4,9,0,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45979 : Forces 14 118 12 [1,6,11,0,4,9,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84583⟩, True.intro⟩, True.intro⟩, step84584⟩, True.intro⟩, step84585⟩, True.intro⟩, step84586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45980 : Forces 14 118 12 [1,6,0,11,4,9,0,10,0,8,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step84587 : Forces 14 118 13 [1,6,0,0,4,9,11,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step160191 : Forces 14 118 15 [1,6,12,0,4,9,11,10,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160192 : Forces 14 118 15 [1,6,12,14,4,9,11,10,0,8,0,2,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step160193 : Forces 14 118 15 [1,6,12,0,4,9,11,10,14,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step160194 : Forces 14 118 15 [1,6,12,0,4,9,11,10,0,8,14,2,3] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step131869 : Forces 14 118 14 [1,6,12,0,4,9,11,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160193⟩, True.intro⟩, step160194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84588 : Forces 14 118 13 [1,6,12,0,4,9,11,10,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step131869
  decide +kernel

theorem step84589 : Forces 14 118 13 [1,6,0,12,4,9,11,10,0,8,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x366ad46ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step84590 : Forces 14 118 13 [1,6,0,0,4,9,11,10,12,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step84591 : Forces 14 118 13 [1,6,0,0,4,9,11,10,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step45981 : Forces 14 118 12 [1,6,0,0,4,9,11,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84588⟩, step84589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84590⟩, True.intro⟩, step84591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45982 : Forces 14 118 12 [1,6,0,0,4,9,0,10,11,8,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step45983 : Forces 14 118 12 [1,6,0,0,4,9,0,10,0,8,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24800 : Forces 14 118 11 [1,6,0,0,4,9,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45979⟩, step45980⟩, True.intro⟩, True.intro⟩, step45981⟩, True.intro⟩, step45982⟩, True.intro⟩, step45983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45984 : Forces 14 118 12 [1,6,0,0,4,9,0,0,10,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step45985 : Forces 14 118 12 [1,6,11,0,4,9,0,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step45986 : Forces 14 118 12 [1,6,0,11,4,9,0,0,10,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step45987 : Forces 14 118 12 [1,6,0,0,4,9,11,0,10,8,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x366ad435692a520e250612828f34518828c2),(540,p 0x6cc5a8990838b1c318818c2),(271,p 0x842018c6)] ?_
  decide +kernel

theorem step45988 : Forces 14 118 12 [1,6,0,0,4,9,0,11,10,8,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step45989 : Forces 14 118 12 [1,6,0,0,4,9,0,0,10,8,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24801 : Forces 14 118 11 [1,6,0,0,4,9,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step45984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45985⟩, step45986⟩, True.intro⟩, True.intro⟩, step45987⟩, step45988⟩, True.intro⟩, True.intro⟩, step45989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24802 : Forces 14 118 11 [1,6,0,0,4,9,0,0,0,8,10,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b5511ce60e728d24318818c2),(1363,p 0x154d11ce60e728d1c318818c2),(1364,p 0x2a88e738b1c318818c2),(1363,p 0x44739c2108)] ?_
  decide +kernel

theorem step13170 : Forces 14 118 10 [1,6,0,0,4,9,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step24796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24797⟩, step24798⟩, True.intro⟩, True.intro⟩, step24799⟩, step24800⟩, step24801⟩, True.intro⟩, step24802⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
