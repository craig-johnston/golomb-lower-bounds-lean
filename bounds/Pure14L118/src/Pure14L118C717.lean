import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19441 : Forces 14 118 10 [1,4,0,0,0,0,0,7,0,3,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step36744 : Forces 14 118 11 [1,4,9,0,0,0,0,7,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step36745 : Forces 14 118 11 [1,4,9,10,0,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946)] ?_
  decide +kernel

theorem step69721 : Forces 14 118 12 [1,4,9,0,10,0,0,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69722 : Forces 14 118 12 [1,4,9,11,10,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step116141 : Forces 14 118 13 [1,4,9,0,10,11,0,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116142 : Forces 14 118 13 [1,4,9,12,10,11,0,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step178022 : Forces 14 118 16 [1,4,9,0,10,11,12,7,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178023 : Forces 14 118 16 [1,4,9,15,10,11,12,7,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step183580 : Forces 14 118 17 [1,4,9,0,10,11,12,7,15,3,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183581 : Forces 14 118 17 [1,4,9,16,10,11,12,7,15,3,0,6,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step183582 : Forces 14 118 17 [1,4,9,0,10,11,12,7,15,3,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step178024 : Forces 14 118 16 [1,4,9,0,10,11,12,7,15,3,0,6,2] [] Required := by
  refine splitGap ?_ step183580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178025 : Forces 14 118 16 [1,4,9,0,10,11,12,7,0,3,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step169047 : Forces 14 118 15 [1,4,9,0,10,11,12,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178024⟩, True.intro⟩, step178025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151707 : Forces 14 118 14 [1,4,9,0,10,11,12,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169047
  decide +kernel

theorem step116143 : Forces 14 118 13 [1,4,9,0,10,11,12,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151707
  decide +kernel

theorem step116144 : Forces 14 118 13 [1,4,9,0,10,11,0,7,12,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116145 : Forces 14 118 13 [1,4,9,0,10,11,0,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step69723 : Forces 14 118 12 [1,4,9,0,10,11,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116142⟩, True.intro⟩, True.intro⟩, step116143⟩, True.intro⟩, step116144⟩, True.intro⟩, step116145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116146 : Forces 14 118 13 [1,4,9,0,10,0,11,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116147 : Forces 14 118 13 [1,4,9,12,10,0,11,7,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step178026 : Forces 14 118 16 [1,4,9,0,10,12,11,7,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178027 : Forces 14 118 16 [1,4,9,15,10,12,11,7,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step178028 : Forces 14 118 16 [1,4,9,0,10,12,11,7,15,3,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step178029 : Forces 14 118 16 [1,4,9,0,10,12,11,7,0,3,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step169048 : Forces 14 118 15 [1,4,9,0,10,12,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178028⟩, True.intro⟩, step178029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151708 : Forces 14 118 14 [1,4,9,0,10,12,11,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169048
  decide +kernel

theorem step116148 : Forces 14 118 13 [1,4,9,0,10,12,11,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151708
  decide +kernel

theorem step116149 : Forces 14 118 13 [1,4,9,0,10,0,11,7,12,3,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a85ad244731458a41842082102),(2857,p 0x318c)] ?_
  decide +kernel

theorem step116150 : Forces 14 118 13 [1,4,9,0,10,0,11,7,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69724 : Forces 14 118 12 [1,4,9,0,10,0,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116147⟩, True.intro⟩, step116148⟩, True.intro⟩, True.intro⟩, step116149⟩, True.intro⟩, step116150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69725 : Forces 14 118 12 [1,4,9,0,10,0,0,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69726 : Forces 14 118 12 [1,4,9,0,10,0,0,7,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36746 : Forces 14 118 11 [1,4,9,0,10,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69722⟩, True.intro⟩, step69723⟩, step69724⟩, True.intro⟩, step69725⟩, True.intro⟩, step69726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69727 : Forces 14 118 12 [1,4,9,0,0,10,0,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69728 : Forces 14 118 12 [1,4,9,11,0,10,0,7,0,3,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step116151 : Forces 14 118 13 [1,4,9,0,11,10,0,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116152 : Forces 14 118 13 [1,4,9,12,11,10,0,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step178030 : Forces 14 118 16 [1,4,9,0,11,10,12,7,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178031 : Forces 14 118 16 [1,4,9,15,11,10,12,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step178032 : Forces 14 118 16 [1,4,9,0,11,10,12,7,15,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step178033 : Forces 14 118 16 [1,4,9,0,11,10,12,7,0,3,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step169049 : Forces 14 118 15 [1,4,9,0,11,10,12,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178032⟩, True.intro⟩, step178033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151709 : Forces 14 118 14 [1,4,9,0,11,10,12,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169049
  decide +kernel

theorem step116153 : Forces 14 118 13 [1,4,9,0,11,10,12,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151709
  decide +kernel

theorem step116154 : Forces 14 118 13 [1,4,9,0,11,10,0,7,12,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116155 : Forces 14 118 13 [1,4,9,0,11,10,0,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step69729 : Forces 14 118 12 [1,4,9,0,11,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116152⟩, True.intro⟩, True.intro⟩, step116153⟩, True.intro⟩, step116154⟩, True.intro⟩, step116155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116156 : Forces 14 118 13 [1,4,9,0,0,10,11,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116157 : Forces 14 118 13 [1,4,9,12,0,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step178034 : Forces 14 118 16 [1,4,9,0,12,10,11,7,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178035 : Forces 14 118 16 [1,4,9,15,12,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step178036 : Forces 14 118 16 [1,4,9,0,12,10,11,7,15,3,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step178037 : Forces 14 118 16 [1,4,9,0,12,10,11,7,0,3,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step169050 : Forces 14 118 15 [1,4,9,0,12,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step178034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178036⟩, True.intro⟩, step178037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151710 : Forces 14 118 14 [1,4,9,0,12,10,11,7,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169050
  decide +kernel

theorem step116158 : Forces 14 118 13 [1,4,9,0,12,10,11,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151710
  decide +kernel

theorem step116159 : Forces 14 118 13 [1,4,9,0,0,10,11,7,12,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step116160 : Forces 14 118 13 [1,4,9,0,0,10,11,7,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69730 : Forces 14 118 12 [1,4,9,0,0,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116157⟩, step116158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116159⟩, True.intro⟩, step116160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69731 : Forces 14 118 12 [1,4,9,0,0,10,0,7,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69732 : Forces 14 118 12 [1,4,9,0,0,10,0,7,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36747 : Forces 14 118 11 [1,4,9,0,0,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69728⟩, step69729⟩, True.intro⟩, step69730⟩, True.intro⟩, step69731⟩, True.intro⟩, step69732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36748 : Forces 14 118 11 [1,4,9,0,0,0,10,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step36749 : Forces 14 118 11 [1,4,9,0,0,0,0,7,10,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36750 : Forces 14 118 11 [1,4,9,0,0,0,0,7,0,3,10,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step19442 : Forces 14 118 10 [1,4,9,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36745⟩, step36746⟩, step36747⟩, step36748⟩, True.intro⟩, step36749⟩, True.intro⟩, step36750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36751 : Forces 14 118 11 [1,4,0,9,0,0,0,7,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step36752 : Forces 14 118 11 [1,4,10,9,0,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946)] ?_
  decide +kernel

theorem step36753 : Forces 14 118 11 [1,4,0,9,10,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a8d96941544831439882c518828c2),(370,p 0x6cd5a8b94941544831439882c518828c2)] ?_
  decide +kernel

theorem step36754 : Forces 14 118 11 [1,4,0,9,0,10,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step69733 : Forces 14 118 12 [1,4,0,9,0,0,10,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step69734 : Forces 14 118 12 [1,4,11,9,0,0,10,7,0,3,0,6,2] [] Required := by
  refine priced 20 [(2,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0xd9ab51529281293913452902946)] ?_
  decide +kernel

theorem step69735 : Forces 14 118 12 [1,4,0,9,11,0,10,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e448314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step116161 : Forces 14 118 13 [1,4,0,9,0,11,10,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116162 : Forces 14 118 13 [1,4,12,9,0,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116163 : Forces 14 118 13 [1,4,0,9,12,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step116164 : Forces 14 118 13 [1,4,0,9,0,11,10,7,12,3,0,6,2] [] Required := by
  refine priced 10002 [(9,p 0xd9ab50d5a46ad02d672a394834618830c2),(32,p 0xd9ab50d5a462d02d672a394834618830c2),(21,p 0xd9ab50d5a462d02d672a394834618828c2),(9,p 0x6cd5a86ad2316822394834618828c2),(31,p 0x6cd5a86ad22d6822394834618828c2),(459,p 0x6cd5a86ad22d6822394834518828c2),(22,p 0x366ad4356922394834518828c2),(9,p 0x366ad4356922314834518828c2),(70,p 0x366ad42d692231482c518828c2),(168,p 0x1b356a1e314824418820c2),(69,p 0x1b356a1e294824418820c2),(343,p 0x1b356a1e294824418818c2),(57,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step116165 : Forces 14 118 13 [1,4,0,9,0,11,10,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step69736 : Forces 14 118 12 [1,4,0,9,0,11,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116162⟩, True.intro⟩, step116163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116164⟩, True.intro⟩, step116165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69737 : Forces 14 118 12 [1,4,0,9,0,0,10,7,11,3,0,6,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a1ab48c5a0aa2394834618830c2),(1,p 0x1b356a1ab48b5a0aa2394834518828c2),(3,p 0x1b356a1ab48b5a09a2394834518828c2),(1,p 0xd9ab50d5a49a2394834518828c2),(1,p 0xd9ab50d5a48a231482c418820c2),(1,p 0xd9ab50b5a48a231482c418820c2),(3,p 0x6cd5a889e294824418820c2),(1,p 0x6cd5a889e294824318818c2),(2,p 0x34529418c6)] ?_
  decide +kernel

theorem step69738 : Forces 14 118 12 [1,4,0,9,0,0,10,7,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step36755 : Forces 14 118 11 [1,4,0,9,0,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69734⟩, True.intro⟩, step69735⟩, step69736⟩, True.intro⟩, True.intro⟩, step69737⟩, True.intro⟩, step69738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36756 : Forces 14 118 11 [1,4,0,9,0,0,0,7,10,3,0,6,2] [] Required := by
  refine priced 34 [(2,p 0x6cd5a86ad235682aaa2394834518828c2),(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x89a294a24318818c2)] ?_
  decide +kernel

theorem step36757 : Forces 14 118 11 [1,4,0,9,0,0,0,7,0,3,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282279a294824318818c2),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step19443 : Forces 14 118 10 [1,4,0,9,0,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36752⟩, True.intro⟩, step36753⟩, step36754⟩, step36755⟩, True.intro⟩, step36756⟩, True.intro⟩, step36757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36758 : Forces 14 118 11 [1,4,0,0,9,0,0,7,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step69739 : Forces 14 118 12 [1,4,10,0,9,0,0,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69740 : Forces 14 118 12 [1,4,10,11,9,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step116166 : Forces 14 118 13 [1,4,10,0,9,11,0,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116167 : Forces 14 118 13 [1,4,10,12,9,11,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step151711 : Forces 14 118 14 [1,4,10,0,9,11,12,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151712 : Forces 14 118 14 [1,4,10,13,9,11,12,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step151713 : Forces 14 118 14 [1,4,10,0,9,11,12,7,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step151714 : Forces 14 118 14 [1,4,10,0,9,11,12,7,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step116168 : Forces 14 118 13 [1,4,10,0,9,11,12,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151713⟩, True.intro⟩, step151714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116169 : Forces 14 118 13 [1,4,10,0,9,11,0,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116170 : Forces 14 118 13 [1,4,10,0,9,11,0,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69741 : Forces 14 118 12 [1,4,10,0,9,11,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116167⟩, True.intro⟩, True.intro⟩, step116168⟩, True.intro⟩, step116169⟩, True.intro⟩, step116170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116171 : Forces 14 118 13 [1,4,10,0,9,0,11,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116172 : Forces 14 118 13 [1,4,10,12,9,0,11,7,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151715 : Forces 14 118 14 [1,4,10,0,9,12,11,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151716 : Forces 14 118 14 [1,4,10,13,9,12,11,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step151717 : Forces 14 118 14 [1,4,10,0,9,12,11,7,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step151718 : Forces 14 118 14 [1,4,10,0,9,12,11,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116173 : Forces 14 118 13 [1,4,10,0,9,12,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151717⟩, True.intro⟩, step151718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116174 : Forces 14 118 13 [1,4,10,0,9,0,11,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116175 : Forces 14 118 13 [1,4,10,0,9,0,11,7,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69742 : Forces 14 118 12 [1,4,10,0,9,0,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116172⟩, True.intro⟩, step116173⟩, True.intro⟩, True.intro⟩, step116174⟩, True.intro⟩, step116175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69743 : Forces 14 118 12 [1,4,10,0,9,0,0,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69744 : Forces 14 118 12 [1,4,10,0,9,0,0,7,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36759 : Forces 14 118 11 [1,4,10,0,9,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69740⟩, True.intro⟩, step69741⟩, step69742⟩, True.intro⟩, step69743⟩, True.intro⟩, step69744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36760 : Forces 14 118 11 [1,4,0,10,9,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a8d96941544831439882c518828c2),(370,p 0x6cd5a8b94941544831439882c518828c2)] ?_
  decide +kernel

theorem step69745 : Forces 14 118 12 [1,4,0,0,9,10,0,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step116176 : Forces 14 118 13 [1,4,11,0,9,10,0,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116177 : Forces 14 118 13 [1,4,11,12,9,10,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step116178 : Forces 14 118 13 [1,4,11,0,9,10,12,7,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116179 : Forces 14 118 13 [1,4,11,0,9,10,0,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116180 : Forces 14 118 13 [1,4,11,0,9,10,0,7,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69746 : Forces 14 118 12 [1,4,11,0,9,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116177⟩, True.intro⟩, True.intro⟩, step116178⟩, True.intro⟩, step116179⟩, True.intro⟩, step116180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69747 : Forces 14 118 12 [1,4,0,11,9,10,0,7,0,3,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(555,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step116181 : Forces 14 118 13 [1,4,0,0,9,10,11,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151719 : Forces 14 118 14 [1,4,12,0,9,10,11,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151720 : Forces 14 118 14 [1,4,12,13,9,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step151721 : Forces 14 118 14 [1,4,12,0,9,10,11,7,13,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151722 : Forces 14 118 14 [1,4,12,0,9,10,11,7,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step116182 : Forces 14 118 13 [1,4,12,0,9,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151721⟩, True.intro⟩, step151722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116183 : Forces 14 118 13 [1,4,0,12,9,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step116184 : Forces 14 118 13 [1,4,0,0,9,10,11,7,12,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step116185 : Forces 14 118 13 [1,4,0,0,9,10,11,7,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step69748 : Forces 14 118 12 [1,4,0,0,9,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116182⟩, step116183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116184⟩, True.intro⟩, step116185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69749 : Forces 14 118 12 [1,4,0,0,9,10,0,7,11,3,0,6,2] [] Required := by
  refine priced 10003 [(337,p 0x366ad435691ab41728e614728f34618830c2),(450,p 0x366ad4356916b41524e610728f34518828c2),(112,p 0x366ad4356916b41520e60e728d24418820c2)] ?_
  decide +kernel

theorem step69750 : Forces 14 118 12 [1,4,0,0,9,10,0,7,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step36761 : Forces 14 118 11 [1,4,0,0,9,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69746⟩, step69747⟩, True.intro⟩, True.intro⟩, step69748⟩, True.intro⟩, step69749⟩, True.intro⟩, step69750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69751 : Forces 14 118 12 [1,4,0,0,9,0,10,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step116186 : Forces 14 118 13 [1,4,11,0,9,0,10,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116187 : Forces 14 118 13 [1,4,11,12,9,0,10,7,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151723 : Forces 14 118 14 [1,4,11,0,9,12,10,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151724 : Forces 14 118 14 [1,4,11,13,9,12,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step151725 : Forces 14 118 14 [1,4,11,0,9,12,10,7,13,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151726 : Forces 14 118 14 [1,4,11,0,9,12,10,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116188 : Forces 14 118 13 [1,4,11,0,9,12,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151725⟩, True.intro⟩, step151726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116189 : Forces 14 118 13 [1,4,11,0,9,0,10,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116190 : Forces 14 118 13 [1,4,11,0,9,0,10,7,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69752 : Forces 14 118 12 [1,4,11,0,9,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116187⟩, True.intro⟩, step116188⟩, True.intro⟩, True.intro⟩, step116189⟩, True.intro⟩, step116190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69753 : Forces 14 118 12 [1,4,0,11,9,0,10,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e448314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step116191 : Forces 14 118 13 [1,4,0,0,9,11,10,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116192 : Forces 14 118 13 [1,4,12,0,9,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116193 : Forces 14 118 13 [1,4,0,12,9,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step116194 : Forces 14 118 13 [1,4,0,0,9,11,10,7,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step116195 : Forces 14 118 13 [1,4,0,0,9,11,10,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69754 : Forces 14 118 12 [1,4,0,0,9,11,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116192⟩, step116193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116194⟩, True.intro⟩, step116195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69755 : Forces 14 118 12 [1,4,0,0,9,0,10,7,11,3,0,6,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69756 : Forces 14 118 12 [1,4,0,0,9,0,10,7,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step36762 : Forces 14 118 11 [1,4,0,0,9,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69752⟩, step69753⟩, True.intro⟩, step69754⟩, True.intro⟩, True.intro⟩, step69755⟩, True.intro⟩, step69756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36763 : Forces 14 118 11 [1,4,0,0,9,0,0,7,10,3,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad235682ea94628f34518828c2),(682,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step36764 : Forces 14 118 11 [1,4,0,0,9,0,0,7,0,3,10,6,2] [] Required := by
  refine priced 9998 [(206,p 0x1b35282a990629134518828c2),(103,p 0x1b31282a890628f2c518828c2),(619,p 0x17292826890628d2c418820c2),(103,p 0x1529282288c628d24418820c2),(515,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step19444 : Forces 14 118 10 [1,4,0,0,9,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36759⟩, step36760⟩, True.intro⟩, step36761⟩, step36762⟩, True.intro⟩, step36763⟩, True.intro⟩, step36764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36765 : Forces 14 118 11 [1,4,0,0,0,9,0,7,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step69757 : Forces 14 118 12 [1,4,10,0,0,9,0,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69758 : Forces 14 118 12 [1,4,10,11,0,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step116196 : Forces 14 118 13 [1,4,10,0,11,9,0,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116197 : Forces 14 118 13 [1,4,10,12,11,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step151727 : Forces 14 118 14 [1,4,10,0,11,9,12,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151728 : Forces 14 118 14 [1,4,10,13,11,9,12,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step151729 : Forces 14 118 14 [1,4,10,0,11,9,12,7,13,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step151730 : Forces 14 118 14 [1,4,10,0,11,9,12,7,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step116198 : Forces 14 118 13 [1,4,10,0,11,9,12,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151729⟩, True.intro⟩, step151730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116199 : Forces 14 118 13 [1,4,10,0,11,9,0,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116200 : Forces 14 118 13 [1,4,10,0,11,9,0,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69759 : Forces 14 118 12 [1,4,10,0,11,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116197⟩, True.intro⟩, True.intro⟩, step116198⟩, True.intro⟩, step116199⟩, True.intro⟩, step116200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116201 : Forces 14 118 13 [1,4,10,0,0,9,11,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116202 : Forces 14 118 13 [1,4,10,12,0,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step151731 : Forces 14 118 14 [1,4,10,0,12,9,11,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151732 : Forces 14 118 14 [1,4,10,13,12,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step151733 : Forces 14 118 14 [1,4,10,0,12,9,11,7,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step151734 : Forces 14 118 14 [1,4,10,0,12,9,11,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116203 : Forces 14 118 13 [1,4,10,0,12,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151733⟩, True.intro⟩, step151734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116204 : Forces 14 118 13 [1,4,10,0,0,9,11,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116205 : Forces 14 118 13 [1,4,10,0,0,9,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step69760 : Forces 14 118 12 [1,4,10,0,0,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116202⟩, step116203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116204⟩, True.intro⟩, step116205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69761 : Forces 14 118 12 [1,4,10,0,0,9,0,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69762 : Forces 14 118 12 [1,4,10,0,0,9,0,7,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36766 : Forces 14 118 11 [1,4,10,0,0,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69758⟩, step69759⟩, True.intro⟩, step69760⟩, True.intro⟩, step69761⟩, True.intro⟩, step69762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36767 : Forces 14 118 11 [1,4,0,10,0,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step69763 : Forces 14 118 12 [1,4,0,0,10,9,0,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step116206 : Forces 14 118 13 [1,4,11,0,10,9,0,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116207 : Forces 14 118 13 [1,4,11,12,10,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step116208 : Forces 14 118 13 [1,4,11,0,10,9,12,7,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116209 : Forces 14 118 13 [1,4,11,0,10,9,0,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116210 : Forces 14 118 13 [1,4,11,0,10,9,0,7,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69764 : Forces 14 118 12 [1,4,11,0,10,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116207⟩, True.intro⟩, True.intro⟩, step116208⟩, True.intro⟩, step116209⟩, True.intro⟩, step116210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69765 : Forces 14 118 12 [1,4,0,11,10,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(555,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step116211 : Forces 14 118 13 [1,4,0,0,10,9,11,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151735 : Forces 14 118 14 [1,4,12,0,10,9,11,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151736 : Forces 14 118 14 [1,4,12,13,10,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step151737 : Forces 14 118 14 [1,4,12,0,10,9,11,7,13,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151738 : Forces 14 118 14 [1,4,12,0,10,9,11,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step116212 : Forces 14 118 13 [1,4,12,0,10,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151737⟩, True.intro⟩, step151738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151739 : Forces 14 118 14 [1,4,0,12,10,9,11,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step151740 : Forces 14 118 14 [1,4,13,12,10,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step151741 : Forces 14 118 14 [1,4,0,12,10,9,11,7,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step151742 : Forces 14 118 14 [1,4,0,12,10,9,11,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step116213 : Forces 14 118 13 [1,4,0,12,10,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151741⟩, True.intro⟩, step151742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116214 : Forces 14 118 13 [1,4,0,0,10,9,11,7,12,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step116215 : Forces 14 118 13 [1,4,0,0,10,9,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step69766 : Forces 14 118 12 [1,4,0,0,10,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116212⟩, step116213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116214⟩, True.intro⟩, step116215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69767 : Forces 14 118 12 [1,4,0,0,10,9,0,7,11,3,0,6,2] [] Required := by
  refine priced 10003 [(337,p 0x366ad435691ab41728e614728f34618830c2),(450,p 0x366ad4356916b41524e610728f34518828c2),(112,p 0x366ad4356916b41520e60e728d24418820c2)] ?_
  decide +kernel

theorem step69768 : Forces 14 118 12 [1,4,0,0,10,9,0,7,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step36768 : Forces 14 118 11 [1,4,0,0,10,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69764⟩, step69765⟩, True.intro⟩, True.intro⟩, step69766⟩, True.intro⟩, step69767⟩, True.intro⟩, step69768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69769 : Forces 14 118 12 [1,4,0,0,0,9,10,7,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step116216 : Forces 14 118 13 [1,4,11,0,0,9,10,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116217 : Forces 14 118 13 [1,4,11,12,0,9,10,7,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e3c62902946)] ?_
  decide +kernel

theorem step151743 : Forces 14 118 14 [1,4,11,0,12,9,10,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151744 : Forces 14 118 14 [1,4,11,13,12,9,10,7,0,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c),(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step151745 : Forces 14 118 14 [1,4,11,0,12,9,10,7,13,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151746 : Forces 14 118 14 [1,4,11,0,12,9,10,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116218 : Forces 14 118 13 [1,4,11,0,12,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151745⟩, True.intro⟩, step151746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116219 : Forces 14 118 13 [1,4,11,0,0,9,10,7,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116220 : Forces 14 118 13 [1,4,11,0,0,9,10,7,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69770 : Forces 14 118 12 [1,4,11,0,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116217⟩, step116218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116219⟩, True.intro⟩, step116220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116221 : Forces 14 118 13 [1,4,0,11,0,9,10,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116222 : Forces 14 118 13 [1,4,12,11,0,9,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step151747 : Forces 14 118 14 [1,4,0,11,12,9,10,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step151748 : Forces 14 118 14 [1,4,13,11,12,9,10,7,0,3,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step151749 : Forces 14 118 14 [1,4,0,11,12,9,10,7,13,3,0,6,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step151750 : Forces 14 118 14 [1,4,0,11,12,9,10,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step116223 : Forces 14 118 13 [1,4,0,11,12,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151749⟩, True.intro⟩, step151750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116224 : Forces 14 118 13 [1,4,0,11,0,9,10,7,12,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step116225 : Forces 14 118 13 [1,4,0,11,0,9,10,7,0,3,12,6,2] [] Required := by
  refine priced 10003 [(556,p 0x325a5025271e314824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69771 : Forces 14 118 12 [1,4,0,11,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116222⟩, True.intro⟩, step116223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116224⟩, True.intro⟩, step116225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116226 : Forces 14 118 13 [1,4,0,0,11,9,10,7,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116227 : Forces 14 118 13 [1,4,12,0,11,9,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step151751 : Forces 14 118 14 [1,4,0,12,11,9,10,7,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step151752 : Forces 14 118 14 [1,4,13,12,11,9,10,7,0,3,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step151753 : Forces 14 118 14 [1,4,0,12,11,9,10,7,13,3,0,6,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step151754 : Forces 14 118 14 [1,4,0,12,11,9,10,7,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step116228 : Forces 14 118 13 [1,4,0,12,11,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151753⟩, True.intro⟩, step151754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116229 : Forces 14 118 13 [1,4,0,0,11,9,10,7,12,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step116230 : Forces 14 118 13 [1,4,0,0,11,9,10,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step69772 : Forces 14 118 12 [1,4,0,0,11,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116227⟩, step116228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116229⟩, True.intro⟩, step116230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69773 : Forces 14 118 12 [1,4,0,0,0,9,10,7,11,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step69774 : Forces 14 118 12 [1,4,0,0,0,9,10,7,0,3,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36769 : Forces 14 118 11 [1,4,0,0,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69770⟩, step69771⟩, step69772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69773⟩, True.intro⟩, step69774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36770 : Forces 14 118 11 [1,4,0,0,0,9,0,7,10,3,0,6,2] [] Required := by
  refine priced 10001 [(88,p 0x6cd5a86ad235682a51cc4cf34618830c2),(87,p 0x6cd5a86ad231682a51cc4cf34618830c2),(88,p 0x6cd5a86ad231682a51cc4cf34518828c2),(483,p 0x6cd5a86ad22d682a51cc44f34518828c2),(87,p 0x6cd5a86ad22d682a51cc44d2c518828c2),(132,p 0x6cd5a86ad22d682641cc34b24418820c2)] ?_
  decide +kernel

theorem step36771 : Forces 14 118 11 [1,4,0,0,0,9,0,7,0,3,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19445 : Forces 14 118 10 [1,4,0,0,0,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36766⟩, step36767⟩, step36768⟩, True.intro⟩, step36769⟩, True.intro⟩, step36770⟩, True.intro⟩, step36771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19446 : Forces 14 118 10 [1,4,0,0,0,0,9,7,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step19447 : Forces 14 118 10 [1,4,0,0,0,0,0,7,9,3,0,6,2] [] Required := by
  refine priced 9999 [(131,p 0xd9ab50d5a46ad05d54cf34518828c2),(196,p 0xd9ab50d5a462d055544f34518828c2),(392,p 0xd9ab50d5a45ad055344f34518828c2),(196,p 0xd9ab50d5a45ad055344d2c518828c2),(65,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step19448 : Forces 14 118 10 [1,4,0,0,0,0,0,7,0,3,9,6,2] [] Required := by
  refine priced 7 [(1,p 0x2e5a504d144d2c418820c2)] ?_
  decide +kernel

theorem step10287 : Forces 14 118 9 [1,4,0,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step19441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19442⟩, step19443⟩, step19444⟩, step19445⟩, step19446⟩, True.intro⟩, step19447⟩, True.intro⟩, step19448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4389 : Forces 14 118 8 [1,4,0,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine advance 11 13 ?_ step10287
  decide +kernel

end Pure14L118
