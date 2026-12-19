import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38985 : Forces 14 118 11 [1,7,0,0,0,4,0,9,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step74255 : Forces 14 118 12 [1,7,10,0,0,4,0,9,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step121674 : Forces 14 118 13 [1,7,10,11,0,4,0,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step121675 : Forces 14 118 13 [1,7,10,11,12,4,0,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c8),(555,p 0x1b356a2a4a5044839839ca)] ?_
  decide +kernel

theorem step121676 : Forces 14 118 13 [1,7,10,11,0,4,12,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121677 : Forces 14 118 13 [1,7,10,11,0,4,0,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121678 : Forces 14 118 13 [1,7,10,11,0,4,0,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74256 : Forces 14 118 12 [1,7,10,11,0,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121675⟩, True.intro⟩, step121676⟩, True.intro⟩, step121677⟩, True.intro⟩, step121678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121679 : Forces 14 118 13 [1,7,10,0,11,4,0,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121680 : Forces 14 118 13 [1,7,10,12,11,4,0,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c8),(555,p 0x1b356a2a4a5044839839ca)] ?_
  decide +kernel

theorem step154934 : Forces 14 118 14 [1,7,10,0,11,4,12,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154935 : Forces 14 118 14 [1,7,10,13,11,4,12,9,0,6,0,3,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab51b312814938a4984a4a),(1,p 0x1b356a2a4a50)] ?_
  decide +kernel

theorem step170804 : Forces 14 118 15 [1,7,10,0,11,4,12,9,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170805 : Forces 14 118 15 [1,7,10,14,11,4,12,9,13,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step170806 : Forces 14 118 15 [1,7,10,0,11,4,12,9,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154936 : Forces 14 118 14 [1,7,10,0,11,4,12,9,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step170804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154937 : Forces 14 118 14 [1,7,10,0,11,4,12,9,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step121681 : Forces 14 118 13 [1,7,10,0,11,4,12,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154936⟩, True.intro⟩, step154937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121682 : Forces 14 118 13 [1,7,10,0,11,4,0,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121683 : Forces 14 118 13 [1,7,10,0,11,4,0,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74257 : Forces 14 118 12 [1,7,10,0,11,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121680⟩, True.intro⟩, True.intro⟩, step121681⟩, True.intro⟩, step121682⟩, True.intro⟩, step121683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121684 : Forces 14 118 13 [1,7,10,0,0,4,11,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154938 : Forces 14 118 14 [1,7,10,12,0,4,11,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step154939 : Forces 14 118 14 [1,7,10,12,13,4,11,9,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154940 : Forces 14 118 14 [1,7,10,12,0,4,11,9,13,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step154941 : Forces 14 118 14 [1,7,10,12,0,4,11,9,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step121685 : Forces 14 118 13 [1,7,10,12,0,4,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154940⟩, True.intro⟩, step154941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154942 : Forces 14 118 14 [1,7,10,0,12,4,11,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154943 : Forces 14 118 14 [1,7,10,13,12,4,11,9,0,6,0,3,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab51b312814938a4984a4a),(1,p 0x1b356a2a4a50)] ?_
  decide +kernel

theorem step170807 : Forces 14 118 15 [1,7,10,0,12,4,11,9,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170808 : Forces 14 118 15 [1,7,10,14,12,4,11,9,13,6,0,3,2] [] Required := by
  refine collision 1 5 5 10 43 ?_
  decide +kernel

theorem step170809 : Forces 14 118 15 [1,7,10,0,12,4,11,9,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154944 : Forces 14 118 14 [1,7,10,0,12,4,11,9,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step170807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154945 : Forces 14 118 14 [1,7,10,0,12,4,11,9,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step121686 : Forces 14 118 13 [1,7,10,0,12,4,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154944⟩, True.intro⟩, step154945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121687 : Forces 14 118 13 [1,7,10,0,0,4,11,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121688 : Forces 14 118 13 [1,7,10,0,0,4,11,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74258 : Forces 14 118 12 [1,7,10,0,0,4,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121685⟩, step121686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121687⟩, True.intro⟩, step121688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74259 : Forces 14 118 12 [1,7,10,0,0,4,0,9,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74260 : Forces 14 118 12 [1,7,10,0,0,4,0,9,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38986 : Forces 14 118 11 [1,7,10,0,0,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74256⟩, step74257⟩, True.intro⟩, step74258⟩, True.intro⟩, step74259⟩, True.intro⟩, step74260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38987 : Forces 14 118 11 [1,7,0,10,0,4,0,9,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step74261 : Forces 14 118 12 [1,7,0,0,10,4,0,9,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step121689 : Forces 14 118 13 [1,7,11,0,10,4,0,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121690 : Forces 14 118 13 [1,7,11,12,10,4,0,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c8),(555,p 0x1b356a2a4a5044839839ca)] ?_
  decide +kernel

theorem step154946 : Forces 14 118 14 [1,7,11,0,10,4,12,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154947 : Forces 14 118 14 [1,7,11,13,10,4,12,9,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step154948 : Forces 14 118 14 [1,7,11,0,10,4,12,9,13,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step154949 : Forces 14 118 14 [1,7,11,0,10,4,12,9,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121691 : Forces 14 118 13 [1,7,11,0,10,4,12,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154948⟩, True.intro⟩, step154949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121692 : Forces 14 118 13 [1,7,11,0,10,4,0,9,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121693 : Forces 14 118 13 [1,7,11,0,10,4,0,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step74262 : Forces 14 118 12 [1,7,11,0,10,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121690⟩, True.intro⟩, True.intro⟩, step121691⟩, True.intro⟩, step121692⟩, True.intro⟩, step121693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74263 : Forces 14 118 12 [1,7,0,11,10,4,0,9,0,6,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step74264 : Forces 14 118 12 [1,7,0,0,10,4,11,9,0,6,0,3,2] [] Required := by
  refine priced 84 [(4,p 0x366ad46cd4a0524e29261492913c618830c2),(1,p 0xd9ab515292812938d24318818c2),(5,p 0x6cd5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step74265 : Forces 14 118 12 [1,7,0,0,10,4,0,9,11,6,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad435691ab41528e61272913c618830c2),(278,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51120e60e728d24318818c2)] ?_
  decide +kernel

theorem step74266 : Forces 14 118 12 [1,7,0,0,10,4,0,9,0,6,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38988 : Forces 14 118 11 [1,7,0,0,10,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74262⟩, step74263⟩, True.intro⟩, True.intro⟩, step74264⟩, True.intro⟩, step74265⟩, True.intro⟩, step74266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74267 : Forces 14 118 12 [1,7,0,0,0,4,10,9,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step74268 : Forces 14 118 12 [1,7,11,0,0,4,10,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step74269 : Forces 14 118 12 [1,7,0,11,0,4,10,9,0,6,0,3,2] [] Required := by
  refine priced 10001 [(238,p 0x366ad46cd4a0524e29262641483c618830c2),(159,p 0x366ad46ca4a0524e292622394834418820c2),(913,p 0x1b356a2a525025271e314824418820c2),(39,p 0xd9ab51525281e314824318818c2)] ?_
  decide +kernel

theorem step74270 : Forces 14 118 12 [1,7,0,0,11,4,10,9,0,6,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46cd4a0524e29261492913c618830c2),(371,p 0xd9ab515292812938d24418820c2),(555,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step74271 : Forces 14 118 12 [1,7,0,0,0,4,10,9,11,6,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step74272 : Forces 14 118 12 [1,7,0,0,0,4,10,9,0,6,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38989 : Forces 14 118 11 [1,7,0,0,0,4,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74268⟩, step74269⟩, step74270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74271⟩, True.intro⟩, step74272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38990 : Forces 14 118 11 [1,7,0,0,0,4,0,9,10,6,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38991 : Forces 14 118 11 [1,7,0,0,0,4,0,9,0,6,10,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20993 : Forces 14 118 10 [1,7,0,0,0,4,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38986⟩, step38987⟩, step38988⟩, True.intro⟩, step38989⟩, True.intro⟩, step38990⟩, True.intro⟩, step38991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38992 : Forces 14 118 11 [1,7,0,0,0,4,0,0,9,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step74273 : Forces 14 118 12 [1,7,10,0,0,4,0,0,9,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step74274 : Forces 14 118 12 [1,7,10,11,0,4,0,0,9,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692ea9473111ca40c51862883142),(527,p 0xd9ab50d5a4aaa49cc3c62902946)] ?_
  decide +kernel

theorem step74275 : Forces 14 118 12 [1,7,10,0,11,4,0,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step74276 : Forces 14 118 12 [1,7,10,0,0,4,11,0,9,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74277 : Forces 14 118 12 [1,7,10,0,0,4,0,11,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step74278 : Forces 14 118 12 [1,7,10,0,0,4,0,0,9,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38993 : Forces 14 118 11 [1,7,10,0,0,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step74273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74274⟩, step74275⟩, True.intro⟩, step74276⟩, step74277⟩, True.intro⟩, True.intro⟩, step74278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38994 : Forces 14 118 11 [1,7,0,10,0,4,0,0,9,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step74279 : Forces 14 118 12 [1,7,0,0,10,4,0,0,9,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step121694 : Forces 14 118 13 [1,7,11,0,10,4,0,0,9,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step121695 : Forces 14 118 13 [1,7,11,12,10,4,0,0,9,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step154950 : Forces 14 118 14 [1,7,11,0,10,4,12,0,9,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154951 : Forces 14 118 14 [1,7,11,13,10,4,12,0,9,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step154952 : Forces 14 118 14 [1,7,11,0,10,4,12,13,9,6,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a078e41862083102),(715,p 0x62d6)] ?_
  decide +kernel

theorem step154953 : Forces 14 118 14 [1,7,11,0,10,4,12,0,9,6,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121696 : Forces 14 118 13 [1,7,11,0,10,4,12,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step154950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154952⟩, True.intro⟩, True.intro⟩, step154953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121697 : Forces 14 118 13 [1,7,11,0,10,4,0,12,9,6,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a2241cc1ce5162106)] ?_
  decide +kernel

theorem step121698 : Forces 14 118 13 [1,7,11,0,10,4,0,0,9,6,12,3,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step74280 : Forces 14 118 12 [1,7,11,0,10,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step121694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121695⟩, True.intro⟩, True.intro⟩, step121696⟩, step121697⟩, True.intro⟩, True.intro⟩, step121698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74281 : Forces 14 118 12 [1,7,0,11,10,4,0,0,9,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step74282 : Forces 14 118 12 [1,7,0,0,10,4,11,0,9,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74283 : Forces 14 118 12 [1,7,0,0,10,4,0,11,9,6,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad435691ab41528e61272913c618830c2),(278,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51120e60e728d24318818c2)] ?_
  decide +kernel

theorem step74284 : Forces 14 118 12 [1,7,0,0,10,4,0,0,9,6,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38995 : Forces 14 118 11 [1,7,0,0,10,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step74279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74280⟩, step74281⟩, True.intro⟩, True.intro⟩, step74282⟩, step74283⟩, True.intro⟩, True.intro⟩, step74284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38996 : Forces 14 118 11 [1,7,0,0,0,4,10,0,9,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step38997 : Forces 14 118 11 [1,7,0,0,0,4,0,10,9,6,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38998 : Forces 14 118 11 [1,7,0,0,0,4,0,0,9,6,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step20994 : Forces 14 118 10 [1,7,0,0,0,4,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step38992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38993⟩, step38994⟩, step38995⟩, True.intro⟩, step38996⟩, step38997⟩, True.intro⟩, True.intro⟩, step38998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20995 : Forces 14 118 10 [1,7,0,0,0,4,0,0,0,6,9,3,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11195 : Forces 14 118 9 [1,0,7,0,0,4,0,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38999 : Forces 14 118 11 [1,8,7,0,0,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step39000 : Forces 14 118 11 [1,8,7,10,0,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x6cd5a8daea9473111ca40c51862883142),(285,p 0x1b356a2eaa641cc3c62903146),(858,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step74285 : Forces 14 118 12 [1,8,7,0,10,4,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step74286 : Forces 14 118 12 [1,8,7,11,10,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step74287 : Forces 14 118 12 [1,8,7,0,10,4,11,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step121699 : Forces 14 118 13 [1,8,7,0,10,4,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121700 : Forces 14 118 13 [1,8,7,12,10,4,0,11,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121701 : Forces 14 118 13 [1,8,7,0,10,4,12,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121702 : Forces 14 118 13 [1,8,7,0,10,4,0,11,12,6,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a2241cc1ce5162106)] ?_
  decide +kernel

theorem step121703 : Forces 14 118 13 [1,8,7,0,10,4,0,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74288 : Forces 14 118 12 [1,8,7,0,10,4,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121700⟩, True.intro⟩, True.intro⟩, step121701⟩, True.intro⟩, step121702⟩, True.intro⟩, step121703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121704 : Forces 14 118 13 [1,8,7,0,10,4,0,0,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step121705 : Forces 14 118 13 [1,8,7,12,10,4,0,0,11,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step121706 : Forces 14 118 13 [1,8,7,0,10,4,12,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121707 : Forces 14 118 13 [1,8,7,0,10,4,0,12,11,6,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a2241cc1ce5162106)] ?_
  decide +kernel

theorem step121708 : Forces 14 118 13 [1,8,7,0,10,4,0,0,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step74289 : Forces 14 118 12 [1,8,7,0,10,4,0,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step121704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121705⟩, True.intro⟩, True.intro⟩, step121706⟩, step121707⟩, True.intro⟩, True.intro⟩, step121708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74290 : Forces 14 118 12 [1,8,7,0,10,4,0,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39001 : Forces 14 118 11 [1,8,7,0,10,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74286⟩, True.intro⟩, True.intro⟩, step74287⟩, step74288⟩, step74289⟩, True.intro⟩, step74290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74291 : Forces 14 118 12 [1,8,7,0,0,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step74292 : Forces 14 118 12 [1,8,7,11,0,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(541,p 0x366ad46d529071483111ca40c51852882942),(270,p 0x6cd5a8baa4a0e21061e3148),(270,p 0x6cd5a8aaa4a0e21061e3148),(270,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step74293 : Forces 14 118 12 [1,8,7,0,11,4,10,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step121709 : Forces 14 118 13 [1,8,7,0,0,4,10,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step121710 : Forces 14 118 13 [1,8,7,12,0,4,10,11,0,6,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148),(444,p 0x4a52)] ?_
  decide +kernel

theorem step121711 : Forces 14 118 13 [1,8,7,0,12,4,10,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step154954 : Forces 14 118 14 [1,8,7,0,0,4,10,11,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154955 : Forces 14 118 14 [1,8,7,13,0,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step186813 : Forces 14 118 20 [1,8,7,0,13,4,10,11,12,6,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186814 : Forces 14 118 20 [1,8,7,19,13,4,10,11,12,6,0,3,2] [] Required := by
  refine collision 2 5 6 10 39 ?_
  decide +kernel

theorem step186815 : Forces 14 118 20 [1,8,7,0,13,4,10,11,12,6,19,3,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step186664 : Forces 14 118 19 [1,8,7,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step186813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186067 : Forces 14 118 18 [1,8,7,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine advance 8 10 ?_ step186664
  decide +kernel

theorem step184154 : Forces 14 118 17 [1,8,7,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186067
  decide +kernel

theorem step179330 : Forces 14 118 16 [1,8,7,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184154
  decide +kernel

theorem step170810 : Forces 14 118 15 [1,8,7,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179330
  decide +kernel

theorem step154956 : Forces 14 118 14 [1,8,7,0,13,4,10,11,12,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170810
  decide +kernel

theorem step154957 : Forces 14 118 14 [1,8,7,0,0,4,10,11,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121712 : Forces 14 118 13 [1,8,7,0,0,4,10,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step154954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154955⟩, step154956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121713 : Forces 14 118 13 [1,8,7,0,0,4,10,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74294 : Forces 14 118 12 [1,8,7,0,0,4,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121710⟩, step121711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121712⟩, True.intro⟩, step121713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121714 : Forces 14 118 13 [1,8,7,0,0,4,10,0,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step121715 : Forces 14 118 13 [1,8,7,12,0,4,10,0,11,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c62903146)] ?_
  decide +kernel

theorem step121716 : Forces 14 118 13 [1,8,7,0,12,4,10,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121717 : Forces 14 118 13 [1,8,7,0,0,4,10,12,11,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682278c41852082902),(527,p 0x366ad435692268c41842082102)] ?_
  decide +kernel

theorem step121718 : Forces 14 118 13 [1,8,7,0,0,4,10,0,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step74295 : Forces 14 118 12 [1,8,7,0,0,4,10,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step121714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121715⟩, step121716⟩, True.intro⟩, True.intro⟩, step121717⟩, True.intro⟩, True.intro⟩, step121718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74296 : Forces 14 118 12 [1,8,7,0,0,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39002 : Forces 14 118 11 [1,8,7,0,0,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74292⟩, step74293⟩, True.intro⟩, True.intro⟩, step74294⟩, step74295⟩, True.intro⟩, step74296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74297 : Forces 14 118 12 [1,8,7,0,0,4,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step74298 : Forces 14 118 12 [1,8,7,11,0,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step74299 : Forces 14 118 12 [1,8,7,0,11,4,0,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step74300 : Forces 14 118 12 [1,8,7,0,0,4,11,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step121719 : Forces 14 118 13 [1,8,7,0,0,4,0,10,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121720 : Forces 14 118 13 [1,8,7,12,0,4,0,10,11,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step121721 : Forces 14 118 13 [1,8,7,0,12,4,0,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121722 : Forces 14 118 13 [1,8,7,0,0,4,12,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121723 : Forces 14 118 13 [1,8,7,0,0,4,0,10,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step74301 : Forces 14 118 12 [1,8,7,0,0,4,0,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step121719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121720⟩, step121721⟩, True.intro⟩, step121722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74302 : Forces 14 118 12 [1,8,7,0,0,4,0,10,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39003 : Forces 14 118 11 [1,8,7,0,0,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74298⟩, step74299⟩, True.intro⟩, step74300⟩, True.intro⟩, step74301⟩, True.intro⟩, step74302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39004 : Forces 14 118 11 [1,8,7,0,0,4,0,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step39005 : Forces 14 118 11 [1,8,7,0,0,4,0,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20996 : Forces 14 118 10 [1,8,7,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39000⟩, step39001⟩, True.intro⟩, step39002⟩, step39003⟩, step39004⟩, True.intro⟩, step39005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11196 : Forces 14 118 9 [1,8,7,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20996
  decide +kernel

theorem step11197 : Forces 14 118 9 [1,0,7,8,0,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(377,p 0xd9ab51b5d528e62239481ca31a3082),(189,p 0xd9ab51b55524e61e314818a3122082),(377,p 0x6cd5a8aaa990730f18a4122082),(378,p 0x6cd5a8aaa890730d18a4122082),(188,p 0x4d11ce70e1082)] ?_
  decide +kernel

theorem step11198 : Forces 14 118 9 [1,0,7,0,8,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0xd9ab51b6d528e612728f1c831a3082),(555,p 0xd9ab5154d120e60e728d10830e1882)] ?_
  decide +kernel

theorem step20997 : Forces 14 118 10 [1,0,7,0,0,4,8,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step74303 : Forces 14 118 12 [1,9,7,0,0,4,8,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step74304 : Forces 14 118 12 [1,9,7,11,0,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(541,p 0x366ad46d529071483111ca40c51852882942),(270,p 0x6cd5a8baa4a0e21061e3148),(270,p 0x6cd5a8aaa4a0e21061e3148),(270,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step74305 : Forces 14 118 12 [1,9,7,0,11,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46d9290714830941478e41862083102),(1,p 0x6cd5a8aa6420e2106162106)] ?_
  decide +kernel

theorem step154958 : Forces 14 118 14 [1,9,7,0,0,4,8,11,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154959 : Forces 14 118 14 [1,9,7,13,0,4,8,11,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8a94940a49c4a4c4472903146),(1250,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step154960 : Forces 14 118 14 [1,9,7,0,13,4,8,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154961 : Forces 14 118 14 [1,9,7,0,0,4,8,11,13,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step154962 : Forces 14 118 14 [1,9,7,0,0,4,8,11,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step121724 : Forces 14 118 13 [1,9,7,0,0,4,8,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step154958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154959⟩, step154960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154961⟩, True.intro⟩, step154962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74306 : Forces 14 118 12 [1,9,7,0,0,4,8,11,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step121724
  decide +kernel

theorem step74307 : Forces 14 118 12 [1,9,7,0,0,4,8,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74308 : Forces 14 118 12 [1,9,7,0,0,4,8,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39006 : Forces 14 118 11 [1,9,7,0,0,4,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74304⟩, step74305⟩, True.intro⟩, True.intro⟩, step74306⟩, step74307⟩, True.intro⟩, step74308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20998 : Forces 14 118 10 [1,9,7,0,0,4,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39006
  decide +kernel

theorem step20999 : Forces 14 118 10 [1,0,7,9,0,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step21000 : Forces 14 118 10 [1,0,7,0,9,4,8,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step21001 : Forces 14 118 10 [1,0,7,0,0,4,8,9,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21002 : Forces 14 118 10 [1,0,7,0,0,4,8,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21003 : Forces 14 118 10 [1,0,7,0,0,4,8,0,0,6,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11199 : Forces 14 118 9 [1,0,7,0,0,4,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20998⟩, True.intro⟩, step20999⟩, step21000⟩, True.intro⟩, True.intro⟩, step21001⟩, step21002⟩, True.intro⟩, step21003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21004 : Forces 14 118 10 [1,0,7,0,0,4,0,8,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step74309 : Forces 14 118 12 [1,9,7,0,0,4,0,8,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step74310 : Forces 14 118 12 [1,9,7,11,0,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x366ad46cd4a0a94731320a40c51862883142),(119,p 0xd9ab51529282641cc3c62902946),(595,p 0x6cd5a8a94941320e61e3148),(119,p 0x6cd5a8a94941320e61a3148),(120,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step121725 : Forces 14 118 13 [1,9,7,0,11,4,0,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121726 : Forces 14 118 13 [1,9,7,12,11,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121727 : Forces 14 118 13 [1,9,7,0,11,4,12,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121728 : Forces 14 118 13 [1,9,7,0,11,4,0,8,12,6,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a2241cc1ce5162106)] ?_
  decide +kernel

theorem step121729 : Forces 14 118 13 [1,9,7,0,11,4,0,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74311 : Forces 14 118 12 [1,9,7,0,11,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121726⟩, True.intro⟩, True.intro⟩, step121727⟩, True.intro⟩, step121728⟩, True.intro⟩, step121729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121730 : Forces 14 118 13 [1,9,7,0,0,4,11,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step121731 : Forces 14 118 13 [1,9,7,12,0,4,11,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step121732 : Forces 14 118 13 [1,9,7,0,12,4,11,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121733 : Forces 14 118 13 [1,9,7,0,0,4,11,8,12,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682278c41852082902),(527,p 0x366ad435692268c41842082102)] ?_
  decide +kernel

theorem step121734 : Forces 14 118 13 [1,9,7,0,0,4,11,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74312 : Forces 14 118 12 [1,9,7,0,0,4,11,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121731⟩, step121732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121733⟩, True.intro⟩, step121734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74313 : Forces 14 118 12 [1,9,7,0,0,4,0,8,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74314 : Forces 14 118 12 [1,9,7,0,0,4,0,8,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39007 : Forces 14 118 11 [1,9,7,0,0,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74310⟩, step74311⟩, True.intro⟩, step74312⟩, True.intro⟩, step74313⟩, True.intro⟩, step74314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21005 : Forces 14 118 10 [1,9,7,0,0,4,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39007
  decide +kernel

theorem step21006 : Forces 14 118 10 [1,0,7,9,0,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step21007 : Forces 14 118 10 [1,0,7,0,9,4,0,8,0,6,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step21008 : Forces 14 118 10 [1,0,7,0,0,4,9,8,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21009 : Forces 14 118 10 [1,0,7,0,0,4,0,8,9,6,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21010 : Forces 14 118 10 [1,0,7,0,0,4,0,8,0,6,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11200 : Forces 14 118 9 [1,0,7,0,0,4,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21005⟩, True.intro⟩, step21006⟩, step21007⟩, True.intro⟩, step21008⟩, True.intro⟩, step21009⟩, True.intro⟩, step21010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11201 : Forces 14 118 9 [1,0,7,0,0,4,0,0,8,6,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11202 : Forces 14 118 9 [1,0,7,0,0,4,0,0,0,6,8,3,2] [] Required := by
  refine priced 10000 [(593,p 0x36ba649cc44f1483162882),(85,p 0x2eba649cc3cd1483122082),(169,p 0x2eaa649cc3cd1083122082),(170,p 0x2e9a641cc3cd1083122082),(169,p 0x269a239cc34b10830e1882),(424,p 0x9a688e730d14840e1882),(85,p 0x2698e738b10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4757 : Forces 14 118 8 [1,0,7,0,0,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11196⟩, True.intro⟩, step11197⟩, step11198⟩, True.intro⟩, step11199⟩, step11200⟩, step11201⟩, True.intro⟩, step11202⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
