import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30700 : Forces 14 118 11 [1,3,0,0,0,9,0,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step56940 : Forces 14 118 12 [1,3,10,0,0,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56941 : Forces 14 118 12 [1,3,10,11,0,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a3148),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step97738 : Forces 14 118 13 [1,3,10,0,11,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97739 : Forces 14 118 13 [1,3,10,12,11,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step175264 : Forces 14 118 16 [1,3,10,0,11,9,12,7,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175265 : Forces 14 118 16 [1,3,10,15,11,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step175266 : Forces 14 118 16 [1,3,10,0,11,9,12,7,15,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175267 : Forces 14 118 16 [1,3,10,0,11,9,12,7,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step164487 : Forces 14 118 15 [1,3,10,0,11,9,12,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175266⟩, True.intro⟩, step175267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138877 : Forces 14 118 14 [1,3,10,0,11,9,12,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164487
  decide +kernel

theorem step97740 : Forces 14 118 13 [1,3,10,0,11,9,12,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138877
  decide +kernel

theorem step175268 : Forces 14 118 16 [1,3,10,0,11,9,0,7,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175269 : Forces 14 118 16 [1,3,10,15,11,9,0,7,12,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step175270 : Forces 14 118 16 [1,3,10,0,11,9,15,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 10 24 ?_
  decide +kernel

theorem step175271 : Forces 14 118 16 [1,3,10,0,11,9,0,7,12,5,15,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164488 : Forces 14 118 15 [1,3,10,0,11,9,0,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175269⟩, True.intro⟩, True.intro⟩, step175270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138878 : Forces 14 118 14 [1,3,10,0,11,9,0,7,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164488
  decide +kernel

theorem step97741 : Forces 14 118 13 [1,3,10,0,11,9,0,7,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138878
  decide +kernel

theorem step97742 : Forces 14 118 13 [1,3,10,0,11,9,0,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56942 : Forces 14 118 12 [1,3,10,0,11,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97739⟩, True.intro⟩, True.intro⟩, step97740⟩, True.intro⟩, step97741⟩, True.intro⟩, step97742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97743 : Forces 14 118 13 [1,3,10,0,0,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97744 : Forces 14 118 13 [1,3,10,12,0,9,11,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step175272 : Forces 14 118 16 [1,3,10,0,12,9,11,7,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175273 : Forces 14 118 16 [1,3,10,15,12,9,11,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step175274 : Forces 14 118 16 [1,3,10,0,12,9,11,7,15,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step175275 : Forces 14 118 16 [1,3,10,0,12,9,11,7,0,5,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step164489 : Forces 14 118 15 [1,3,10,0,12,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175274⟩, True.intro⟩, step175275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138879 : Forces 14 118 14 [1,3,10,0,12,9,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164489
  decide +kernel

theorem step97745 : Forces 14 118 13 [1,3,10,0,12,9,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138879
  decide +kernel

theorem step97746 : Forces 14 118 13 [1,3,10,0,0,9,11,7,12,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step97747 : Forces 14 118 13 [1,3,10,0,0,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56943 : Forces 14 118 12 [1,3,10,0,0,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97744⟩, step97745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97746⟩, True.intro⟩, step97747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56944 : Forces 14 118 12 [1,3,10,0,0,9,0,7,11,5,0,6,2] [] Required := by
  refine priced 9997 [(294,p 0x366ad435691ab41528e62278c41862083102),(588,p 0x366ad4356918b41528e62268a41852082902),(883,p 0x1ce7162108)] ?_
  decide +kernel

theorem step56945 : Forces 14 118 12 [1,3,10,0,0,9,0,7,0,5,11,6,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30701 : Forces 14 118 11 [1,3,10,0,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56941⟩, step56942⟩, True.intro⟩, step56943⟩, True.intro⟩, step56944⟩, True.intro⟩, step56945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56946 : Forces 14 118 12 [1,3,0,10,0,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step97748 : Forces 14 118 13 [1,3,11,10,0,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step97749 : Forces 14 118 13 [1,3,11,10,12,9,0,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step97750 : Forces 14 118 13 [1,3,11,10,0,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step97751 : Forces 14 118 13 [1,3,11,10,0,9,0,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 24 ?_
  decide +kernel

theorem step97752 : Forces 14 118 13 [1,3,11,10,0,9,0,7,0,5,12,6,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step56947 : Forces 14 118 12 [1,3,11,10,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97749⟩, True.intro⟩, step97750⟩, True.intro⟩, step97751⟩, True.intro⟩, step97752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97753 : Forces 14 118 13 [1,3,0,10,11,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97754 : Forces 14 118 13 [1,3,12,10,11,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step97755 : Forces 14 118 13 [1,3,0,10,11,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97756 : Forces 14 118 13 [1,3,0,10,11,9,0,7,12,5,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step97757 : Forces 14 118 13 [1,3,0,10,11,9,0,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56948 : Forces 14 118 12 [1,3,0,10,11,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97755⟩, True.intro⟩, step97756⟩, True.intro⟩, step97757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97758 : Forces 14 118 13 [1,3,0,10,0,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step138880 : Forces 14 118 14 [1,3,12,10,0,9,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step138881 : Forces 14 118 14 [1,3,12,10,13,9,11,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step138882 : Forces 14 118 14 [1,3,12,10,0,9,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138883 : Forces 14 118 14 [1,3,12,10,0,9,11,7,0,5,13,6,2] [] Required := by
  refine collision 0 4 9 13 26 ?_
  decide +kernel

theorem step97759 : Forces 14 118 13 [1,3,12,10,0,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138882⟩, True.intro⟩, step138883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138884 : Forces 14 118 14 [1,3,0,10,12,9,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138885 : Forces 14 118 14 [1,3,13,10,12,9,11,7,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step138886 : Forces 14 118 14 [1,3,0,10,12,9,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138887 : Forces 14 118 14 [1,3,0,10,12,9,11,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97760 : Forces 14 118 13 [1,3,0,10,12,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138886⟩, True.intro⟩, step138887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97761 : Forces 14 118 13 [1,3,0,10,0,9,11,7,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97762 : Forces 14 118 13 [1,3,0,10,0,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56949 : Forces 14 118 12 [1,3,0,10,0,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97759⟩, True.intro⟩, step97760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97761⟩, True.intro⟩, step97762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56950 : Forces 14 118 12 [1,3,0,10,0,9,0,7,11,5,0,6,2] [] Required := by
  refine priced 42 [(3,p 0x366ad435691ab41528e622394834618830c2),(1,p 0xd9ab51320e61a294824418820c2)] ?_
  decide +kernel

theorem step56951 : Forces 14 118 12 [1,3,0,10,0,9,0,7,0,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30702 : Forces 14 118 11 [1,3,0,10,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56947⟩, True.intro⟩, step56948⟩, True.intro⟩, step56949⟩, True.intro⟩, step56950⟩, True.intro⟩, step56951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56952 : Forces 14 118 12 [1,3,0,0,10,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97763 : Forces 14 118 13 [1,3,11,0,10,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97764 : Forces 14 118 13 [1,3,11,12,10,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step97765 : Forces 14 118 13 [1,3,11,0,10,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97766 : Forces 14 118 13 [1,3,11,0,10,9,0,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step97767 : Forces 14 118 13 [1,3,11,0,10,9,0,7,0,5,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56953 : Forces 14 118 12 [1,3,11,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97764⟩, True.intro⟩, True.intro⟩, step97765⟩, True.intro⟩, step97766⟩, True.intro⟩, step97767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97768 : Forces 14 118 13 [1,3,0,11,10,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97769 : Forces 14 118 13 [1,3,12,11,10,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step97770 : Forces 14 118 13 [1,3,0,11,10,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97771 : Forces 14 118 13 [1,3,0,11,10,9,0,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step97772 : Forces 14 118 13 [1,3,0,11,10,9,0,7,0,5,12,6,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd4a0a94730839441c834518828c2),(1177,p 0x2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step56954 : Forces 14 118 12 [1,3,0,11,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97770⟩, True.intro⟩, step97771⟩, True.intro⟩, step97772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97773 : Forces 14 118 13 [1,3,0,0,10,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138888 : Forces 14 118 14 [1,3,12,0,10,9,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138889 : Forces 14 118 14 [1,3,12,13,10,9,11,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step138890 : Forces 14 118 14 [1,3,12,0,10,9,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138891 : Forces 14 118 14 [1,3,12,0,10,9,11,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97774 : Forces 14 118 13 [1,3,12,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138890⟩, True.intro⟩, step138891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138892 : Forces 14 118 14 [1,3,0,12,10,9,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138893 : Forces 14 118 14 [1,3,13,12,10,9,11,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step138894 : Forces 14 118 14 [1,3,0,12,10,9,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138895 : Forces 14 118 14 [1,3,0,12,10,9,11,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97775 : Forces 14 118 13 [1,3,0,12,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138894⟩, True.intro⟩, step138895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97776 : Forces 14 118 13 [1,3,0,0,10,9,11,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step97777 : Forces 14 118 13 [1,3,0,0,10,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56955 : Forces 14 118 12 [1,3,0,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97774⟩, step97775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97776⟩, True.intro⟩, step97777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56956 : Forces 14 118 12 [1,3,0,0,10,9,0,7,11,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56957 : Forces 14 118 12 [1,3,0,0,10,9,0,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30703 : Forces 14 118 11 [1,3,0,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56953⟩, step56954⟩, True.intro⟩, True.intro⟩, step56955⟩, True.intro⟩, step56956⟩, True.intro⟩, step56957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56958 : Forces 14 118 12 [1,3,0,0,0,9,10,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97778 : Forces 14 118 13 [1,3,11,0,0,9,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97779 : Forces 14 118 13 [1,3,11,12,0,9,10,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step138896 : Forces 14 118 14 [1,3,11,0,12,9,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138897 : Forces 14 118 14 [1,3,11,13,12,9,10,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step181752 : Forces 14 118 17 [1,3,11,0,12,9,10,7,13,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181753 : Forces 14 118 17 [1,3,11,16,12,9,10,7,13,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step181754 : Forces 14 118 17 [1,3,11,0,12,9,10,7,13,5,16,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175276 : Forces 14 118 16 [1,3,11,0,12,9,10,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step181752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164490 : Forces 14 118 15 [1,3,11,0,12,9,10,7,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175276
  decide +kernel

theorem step138898 : Forces 14 118 14 [1,3,11,0,12,9,10,7,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164490
  decide +kernel

theorem step138899 : Forces 14 118 14 [1,3,11,0,12,9,10,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97780 : Forces 14 118 13 [1,3,11,0,12,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138898⟩, True.intro⟩, step138899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97781 : Forces 14 118 13 [1,3,11,0,0,9,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97782 : Forces 14 118 13 [1,3,11,0,0,9,10,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56959 : Forces 14 118 12 [1,3,11,0,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97779⟩, step97780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97781⟩, True.intro⟩, step97782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97783 : Forces 14 118 13 [1,3,0,11,0,9,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97784 : Forces 14 118 13 [1,3,12,11,0,9,10,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step138900 : Forces 14 118 14 [1,3,0,11,12,9,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138901 : Forces 14 118 14 [1,3,13,11,12,9,10,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138902 : Forces 14 118 14 [1,3,0,11,12,9,10,7,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138903 : Forces 14 118 14 [1,3,0,11,12,9,10,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97785 : Forces 14 118 13 [1,3,0,11,12,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138902⟩, True.intro⟩, step138903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97786 : Forces 14 118 13 [1,3,0,11,0,9,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97787 : Forces 14 118 13 [1,3,0,11,0,9,10,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56960 : Forces 14 118 12 [1,3,0,11,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97784⟩, True.intro⟩, step97785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97786⟩, True.intro⟩, step97787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97788 : Forces 14 118 13 [1,3,0,0,11,9,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138904 : Forces 14 118 14 [1,3,12,0,11,9,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138905 : Forces 14 118 14 [1,3,12,13,11,9,10,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step138906 : Forces 14 118 14 [1,3,12,0,11,9,10,7,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step138907 : Forces 14 118 14 [1,3,12,0,11,9,10,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97789 : Forces 14 118 13 [1,3,12,0,11,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138906⟩, True.intro⟩, step138907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138908 : Forces 14 118 14 [1,3,0,12,11,9,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138909 : Forces 14 118 14 [1,3,13,12,11,9,10,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138910 : Forces 14 118 14 [1,3,0,12,11,9,10,7,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step138911 : Forces 14 118 14 [1,3,0,12,11,9,10,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97790 : Forces 14 118 13 [1,3,0,12,11,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138910⟩, True.intro⟩, step138911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97791 : Forces 14 118 13 [1,3,0,0,11,9,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97792 : Forces 14 118 13 [1,3,0,0,11,9,10,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56961 : Forces 14 118 12 [1,3,0,0,11,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97789⟩, step97790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97791⟩, True.intro⟩, step97792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56962 : Forces 14 118 12 [1,3,0,0,0,9,10,7,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044f2c518828c2)] ?_
  decide +kernel

theorem step56963 : Forces 14 118 12 [1,3,0,0,0,9,10,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30704 : Forces 14 118 11 [1,3,0,0,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56959⟩, step56960⟩, step56961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56962⟩, True.intro⟩, step56963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30705 : Forces 14 118 11 [1,3,0,0,0,9,0,7,10,5,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x6cd5a86ad231682a51cc44f34618830c2),(645,p 0x6cd5a86ad22d682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step30706 : Forces 14 118 11 [1,3,0,0,0,9,0,7,0,5,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step16605 : Forces 14 118 10 [1,3,0,0,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30701⟩, step30702⟩, step30703⟩, True.intro⟩, step30704⟩, True.intro⟩, step30705⟩, True.intro⟩, step30706⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
