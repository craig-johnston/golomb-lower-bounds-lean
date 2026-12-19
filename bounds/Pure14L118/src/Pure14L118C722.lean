import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4437 : Forces 14 118 8 [1,0,0,0,0,5,0,0,0,3,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d754939889e6962882),(2,p 0x366ad45554c839879a4922082),(2,p 0x6ad64d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19466 : Forces 14 118 10 [1,7,0,0,0,5,0,0,0,3,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36815 : Forces 14 118 11 [1,7,9,0,0,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step36816 : Forces 14 118 11 [1,7,9,10,0,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step69853 : Forces 14 118 12 [1,7,9,0,10,5,0,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69854 : Forces 14 118 12 [1,7,9,11,10,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step69855 : Forces 14 118 12 [1,7,9,0,10,5,11,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step116321 : Forces 14 118 13 [1,7,9,0,10,5,0,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116322 : Forces 14 118 13 [1,7,9,12,10,5,0,11,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116323 : Forces 14 118 13 [1,7,9,0,10,5,12,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step116324 : Forces 14 118 13 [1,7,9,0,10,5,0,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step116325 : Forces 14 118 13 [1,7,9,0,10,5,0,11,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69856 : Forces 14 118 12 [1,7,9,0,10,5,0,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116322⟩, True.intro⟩, True.intro⟩, step116323⟩, True.intro⟩, step116324⟩, True.intro⟩, step116325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69857 : Forces 14 118 12 [1,7,9,0,10,5,0,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(130,p 0x366ad4356936a94730939478c41862083102),(649,p 0x366ad435692ea94730839478c41852082902),(130,p 0x366ad435692a990730739468a41842082102),(260,p 0xc96b5113c73982108)] ?_
  decide +kernel

theorem step69858 : Forces 14 118 12 [1,7,9,0,10,5,0,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36817 : Forces 14 118 11 [1,7,9,0,10,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69854⟩, True.intro⟩, True.intro⟩, step69855⟩, step69856⟩, step69857⟩, True.intro⟩, step69858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69859 : Forces 14 118 12 [1,7,9,0,0,5,10,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69860 : Forces 14 118 12 [1,7,9,11,0,5,10,0,0,3,0,4,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step69861 : Forces 14 118 12 [1,7,9,0,11,5,10,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step116326 : Forces 14 118 13 [1,7,9,0,0,5,10,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116327 : Forces 14 118 13 [1,7,9,12,0,5,10,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step116328 : Forces 14 118 13 [1,7,9,0,12,5,10,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step116329 : Forces 14 118 13 [1,7,9,0,0,5,10,11,12,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step116330 : Forces 14 118 13 [1,7,9,0,0,5,10,11,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69862 : Forces 14 118 12 [1,7,9,0,0,5,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116327⟩, step116328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116329⟩, True.intro⟩, step116330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69863 : Forces 14 118 12 [1,7,9,0,0,5,10,0,11,3,0,4,2] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e29062278c41852082902),(257,p 0x366ad435692a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step69864 : Forces 14 118 12 [1,7,9,0,0,5,10,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36818 : Forces 14 118 11 [1,7,9,0,0,5,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69860⟩, step69861⟩, True.intro⟩, True.intro⟩, step69862⟩, step69863⟩, True.intro⟩, step69864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69865 : Forces 14 118 12 [1,7,9,0,0,5,0,10,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69866 : Forces 14 118 12 [1,7,9,11,0,5,0,10,0,3,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step69867 : Forces 14 118 12 [1,7,9,0,11,5,0,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step69868 : Forces 14 118 12 [1,7,9,0,0,5,11,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step69869 : Forces 14 118 12 [1,7,9,0,0,5,0,10,11,3,0,4,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad4356916b41528e62278c41852082902),(334,p 0x366ad4356916b41524e62278c41852082902),(333,p 0x366ad4356916b41524e62268c41842082102)] ?_
  decide +kernel

theorem step69870 : Forces 14 118 12 [1,7,9,0,0,5,0,10,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36819 : Forces 14 118 11 [1,7,9,0,0,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69866⟩, step69867⟩, True.intro⟩, step69868⟩, True.intro⟩, step69869⟩, True.intro⟩, step69870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36820 : Forces 14 118 11 [1,7,9,0,0,5,0,0,10,3,0,4,2] [] Required := by
  refine priced 10003 [(323,p 0x6cd5a86ad26d528e62678c41862083102),(322,p 0x6cd5a86ad25d524e62278c41852082902),(323,p 0x6cd5a86ad255324e61e68a41842082102)] ?_
  decide +kernel

theorem step36821 : Forces 14 118 11 [1,7,9,0,0,5,0,0,0,3,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19467 : Forces 14 118 10 [1,7,9,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36816⟩, step36817⟩, True.intro⟩, step36818⟩, step36819⟩, step36820⟩, True.intro⟩, step36821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19468 : Forces 14 118 10 [1,7,0,9,0,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d528e622394834518828c2),(1,p 0xd9ab51555120e61e314824418820c2)] ?_
  decide +kernel

theorem step36822 : Forces 14 118 11 [1,7,0,0,9,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step69871 : Forces 14 118 12 [1,7,10,0,9,5,0,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69872 : Forces 14 118 12 [1,7,10,11,9,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step116331 : Forces 14 118 13 [1,7,10,0,9,5,11,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116332 : Forces 14 118 13 [1,7,10,12,9,5,11,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step116333 : Forces 14 118 13 [1,7,10,0,9,5,11,12,0,3,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a366a50292714930a49488e41862083102),(1,p 0xd9ab51b2d2814938a49878c41862083102),(3,p 0xd9ab51529281a2106)] ?_
  decide +kernel

theorem step116334 : Forces 14 118 13 [1,7,10,0,9,5,11,0,12,3,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab497290714830841478c41852082902),(217,p 0xc96b5084202108)] ?_
  decide +kernel

theorem step116335 : Forces 14 118 13 [1,7,10,0,9,5,11,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69873 : Forces 14 118 12 [1,7,10,0,9,5,11,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116333⟩, step116334⟩, True.intro⟩, step116335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69874 : Forces 14 118 12 [1,7,10,0,9,5,0,11,0,3,0,4,2] [] Required := by
  refine priced 10001 [(133,p 0x366ad46cd4a0a94730a39488e41862083102),(88,p 0x366ad46cd4a0a94730939478c41862083102),(310,p 0x366ad46cb4a0a94730839478c41862083102),(708,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step69875 : Forces 14 118 12 [1,7,10,0,9,5,0,0,11,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69876 : Forces 14 118 12 [1,7,10,0,9,5,0,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36823 : Forces 14 118 11 [1,7,10,0,9,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69872⟩, True.intro⟩, True.intro⟩, step69873⟩, step69874⟩, step69875⟩, True.intro⟩, step69876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36824 : Forces 14 118 11 [1,7,0,10,9,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(370,p 0x6cd5a8baa890730839439c82c418820c2)] ?_
  decide +kernel

theorem step36825 : Forces 14 118 11 [1,7,0,0,9,5,10,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daa520e290610828f34518828c2),(666,p 0x366ad4555210710830d24318818c2)] ?_
  decide +kernel

theorem step36826 : Forces 14 118 11 [1,7,0,0,9,5,0,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(93,p 0x6cd5a8a94941320e610728d2c418820c2),(92,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step36827 : Forces 14 118 11 [1,7,0,0,9,5,0,0,10,3,0,4,2] [] Required := by
  refine priced 10000 [(182,p 0x6cd5a86ad26d528e612728f34618830c2),(363,p 0x6cd5a86ad25d528e610728f34518828c2),(182,p 0x6cd5a86ad25d524e610728f34518828c2),(182,p 0x6cd5a86ad255520e60e728d2c418820c2),(364,p 0x172d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step36828 : Forces 14 118 11 [1,7,0,0,9,5,0,0,0,3,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step19469 : Forces 14 118 10 [1,7,0,0,9,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36823⟩, step36824⟩, True.intro⟩, True.intro⟩, step36825⟩, step36826⟩, step36827⟩, True.intro⟩, step36828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36829 : Forces 14 118 11 [1,7,0,0,0,5,9,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step69877 : Forces 14 118 12 [1,7,10,0,0,5,9,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69878 : Forces 14 118 12 [1,7,10,11,0,5,9,0,0,3,0,4,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step116336 : Forces 14 118 13 [1,7,10,0,11,5,9,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116337 : Forces 14 118 13 [1,7,10,12,11,5,9,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step151797 : Forces 14 118 14 [1,7,10,0,11,5,9,12,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151798 : Forces 14 118 14 [1,7,10,13,11,5,9,12,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step151799 : Forces 14 118 14 [1,7,10,0,11,5,9,12,13,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151800 : Forces 14 118 14 [1,7,10,0,11,5,9,12,0,3,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step116338 : Forces 14 118 13 [1,7,10,0,11,5,9,12,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151799⟩, True.intro⟩, step151800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116339 : Forces 14 118 13 [1,7,10,0,11,5,9,0,12,3,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab497290714830841478c41852082902),(217,p 0xc96b5084202108)] ?_
  decide +kernel

theorem step116340 : Forces 14 118 13 [1,7,10,0,11,5,9,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69879 : Forces 14 118 12 [1,7,10,0,11,5,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116338⟩, step116339⟩, True.intro⟩, step116340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116341 : Forces 14 118 13 [1,7,10,0,0,5,9,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116342 : Forces 14 118 13 [1,7,10,12,0,5,9,11,0,3,0,4,2] [] Required := by
  refine priced 10006 [(152,p 0x1b356a365a50292714931120a40c51862883142),(303,p 0x1b356a365a5029271493111ca40c51852882942),(909,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step116343 : Forces 14 118 13 [1,7,10,0,12,5,9,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step116344 : Forces 14 118 13 [1,7,10,0,0,5,9,11,12,3,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step116345 : Forces 14 118 13 [1,7,10,0,0,5,9,11,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69880 : Forces 14 118 12 [1,7,10,0,0,5,9,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116342⟩, step116343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116344⟩, True.intro⟩, step116345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69881 : Forces 14 118 12 [1,7,10,0,0,5,9,0,11,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69882 : Forces 14 118 12 [1,7,10,0,0,5,9,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36830 : Forces 14 118 11 [1,7,10,0,0,5,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69878⟩, step69879⟩, True.intro⟩, True.intro⟩, step69880⟩, step69881⟩, True.intro⟩, step69882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36831 : Forces 14 118 11 [1,7,0,10,0,5,9,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e290622394834518828c2),(1,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step36832 : Forces 14 118 11 [1,7,0,0,10,5,9,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daa520e290610828f34518828c2),(666,p 0x366ad4555210710830d24318818c2)] ?_
  decide +kernel

theorem step69883 : Forces 14 118 12 [1,7,0,0,0,5,9,10,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step69884 : Forces 14 118 12 [1,7,11,0,0,5,9,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step69885 : Forces 14 118 12 [1,7,0,11,0,5,9,10,0,3,0,4,2] [] Required := by
  refine priced 10003 [(175,p 0x366ad46cb4a0524e292622394834518828c2),(176,p 0x366ad46ca4a0524e29262239482c518828c2),(351,p 0x1b356a2e525029272239482c418820c2),(702,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69886 : Forces 14 118 12 [1,7,0,0,11,5,9,10,0,3,0,4,2] [] Required := by
  refine priced 9999 [(351,p 0x366ad46cd4a0524e29261492913c618830c2),(175,p 0xd9ab51b292814938f34518828c2),(702,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step69887 : Forces 14 118 12 [1,7,0,0,0,5,9,10,11,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69888 : Forces 14 118 12 [1,7,0,0,0,5,9,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step36833 : Forces 14 118 11 [1,7,0,0,0,5,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69884⟩, step69885⟩, step69886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69887⟩, True.intro⟩, step69888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36834 : Forces 14 118 11 [1,7,0,0,0,5,9,0,10,3,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x6cd5a86ad25ca41c520c44f34518828c2),(1,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(1,p 0x6cd5a86ad254a41c420c3cd24418820c2),(1,p 0x5cb5a842103491c318818c2)] ?_
  decide +kernel

theorem step36835 : Forces 14 118 11 [1,7,0,0,0,5,9,0,0,3,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step19470 : Forces 14 118 10 [1,7,0,0,0,5,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36830⟩, step36831⟩, step36832⟩, True.intro⟩, True.intro⟩, step36833⟩, step36834⟩, True.intro⟩, step36835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36836 : Forces 14 118 11 [1,7,0,0,0,5,0,9,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step69889 : Forces 14 118 12 [1,7,10,0,0,5,0,9,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69890 : Forces 14 118 12 [1,7,10,11,0,5,0,9,0,3,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step116346 : Forces 14 118 13 [1,7,10,0,11,5,0,9,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116347 : Forces 14 118 13 [1,7,10,12,11,5,0,9,0,3,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step116348 : Forces 14 118 13 [1,7,10,0,11,5,12,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step116349 : Forces 14 118 13 [1,7,10,0,11,5,0,9,12,3,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step116350 : Forces 14 118 13 [1,7,10,0,11,5,0,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69891 : Forces 14 118 12 [1,7,10,0,11,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116347⟩, True.intro⟩, True.intro⟩, step116348⟩, True.intro⟩, step116349⟩, True.intro⟩, step116350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116351 : Forces 14 118 13 [1,7,10,0,0,5,11,9,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116352 : Forces 14 118 13 [1,7,10,12,0,5,11,9,0,3,0,4,2] [] Required := by
  refine priced 10006 [(152,p 0x1b356a365a50292714931120a40c51862883142),(303,p 0x1b356a365a5029271493111ca40c51852882942),(909,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step116353 : Forces 14 118 13 [1,7,10,0,12,5,11,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step116354 : Forces 14 118 13 [1,7,10,0,0,5,11,9,12,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step116355 : Forces 14 118 13 [1,7,10,0,0,5,11,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69892 : Forces 14 118 12 [1,7,10,0,0,5,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116352⟩, step116353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116354⟩, True.intro⟩, step116355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69893 : Forces 14 118 12 [1,7,10,0,0,5,0,9,11,3,0,4,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad4356916b41528e62278c41852082902),(334,p 0x366ad4356916b41524e62278c41852082902),(333,p 0x366ad4356916b41524e62268c41842082102)] ?_
  decide +kernel

theorem step69894 : Forces 14 118 12 [1,7,10,0,0,5,0,9,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36837 : Forces 14 118 11 [1,7,10,0,0,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69890⟩, step69891⟩, True.intro⟩, step69892⟩, True.intro⟩, step69893⟩, True.intro⟩, step69894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36838 : Forces 14 118 11 [1,7,0,10,0,5,0,9,0,3,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step36839 : Forces 14 118 11 [1,7,0,0,10,5,0,9,0,3,0,4,2] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(93,p 0x6cd5a8a94941320e610728d2c418820c2),(92,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step69895 : Forces 14 118 12 [1,7,0,0,0,5,10,9,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step69896 : Forces 14 118 12 [1,7,11,0,0,5,10,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step69897 : Forces 14 118 12 [1,7,0,11,0,5,10,9,0,3,0,4,2] [] Required := by
  refine priced 10003 [(175,p 0x366ad46cb4a0524e292622394834518828c2),(176,p 0x366ad46ca4a0524e29262239482c518828c2),(351,p 0x1b356a2e525029272239482c418820c2),(702,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69898 : Forces 14 118 12 [1,7,0,0,11,5,10,9,0,3,0,4,2] [] Required := by
  refine priced 9999 [(351,p 0x366ad46cd4a0524e29261492913c618830c2),(175,p 0xd9ab51b292814938f34518828c2),(702,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step69899 : Forces 14 118 12 [1,7,0,0,0,5,10,9,11,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step69900 : Forces 14 118 12 [1,7,0,0,0,5,10,9,0,3,11,4,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step36840 : Forces 14 118 11 [1,7,0,0,0,5,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69896⟩, step69897⟩, step69898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69899⟩, True.intro⟩, step69900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36841 : Forces 14 118 11 [1,7,0,0,0,5,0,9,10,3,0,4,2] [] Required := by
  refine priced 10001 [(88,p 0x6cd5a86ad235682a51cc4cf34618830c2),(87,p 0x6cd5a86ad231682a51cc4cf34618830c2),(88,p 0x6cd5a86ad231682a51cc4cf34518828c2),(483,p 0x6cd5a86ad22d682a51cc44f34518828c2),(87,p 0x6cd5a86ad22d682a51cc44d2c518828c2),(132,p 0x6cd5a86ad22d682641cc34b24418820c2)] ?_
  decide +kernel

theorem step36842 : Forces 14 118 11 [1,7,0,0,0,5,0,9,0,3,10,4,2] [] Required := by
  refine priced 9999 [(172,p 0x1b29282241cc3cd2c418820c2),(1035,p 0x1729282241cc3cd24318818c2),(172,p 0x1729282241cc34d24318818c2),(345,p 0x1525282239cc34d24318818c2),(517,p 0x1325282239cc3491c318818c2),(345,p 0x1325281e39cc3491c318818c2)] ?_
  decide +kernel

theorem step19471 : Forces 14 118 10 [1,7,0,0,0,5,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36837⟩, step36838⟩, step36839⟩, True.intro⟩, step36840⟩, True.intro⟩, step36841⟩, True.intro⟩, step36842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19472 : Forces 14 118 10 [1,7,0,0,0,5,0,0,9,3,0,4,2] [] Required := by
  refine priced 49 [(2,p 0xd9ab50d5a4baa51cc44f34518828c2),(2,p 0xd9ab50d5a4baa49cc44f34518828c2),(1,p 0xd9ab50d5a4aa641cc3cb24418820c2),(1,p 0x44739c294a1c318818c2)] ?_
  decide +kernel

theorem step19473 : Forces 14 118 10 [1,7,0,0,0,5,0,0,0,3,9,4,2] [] Required := by
  refine priced 10002 [(833,p 0x36aa641cc3cd24418820c2),(834,p 0x2aaa241cc3cd24418820c2)] ?_
  decide +kernel

theorem step10329 : Forces 14 118 9 [1,7,0,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step19466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19467⟩, step19468⟩, step19469⟩, True.intro⟩, step19470⟩, step19471⟩, step19472⟩, True.intro⟩, step19473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4438 : Forces 14 118 8 [1,7,0,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step10329
  decide +kernel

theorem step10330 : Forces 14 118 9 [1,0,7,0,0,5,0,0,0,3,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36843 : Forces 14 118 11 [1,8,7,0,0,5,0,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step36844 : Forces 14 118 11 [1,8,7,10,0,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step36845 : Forces 14 118 11 [1,8,7,0,10,5,0,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step36846 : Forces 14 118 11 [1,8,7,0,0,5,10,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step69901 : Forces 14 118 12 [1,8,7,0,0,5,0,10,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69902 : Forces 14 118 12 [1,8,7,11,0,5,0,10,0,3,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step69903 : Forces 14 118 12 [1,8,7,0,11,5,0,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69904 : Forces 14 118 12 [1,8,7,0,0,5,11,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69905 : Forces 14 118 12 [1,8,7,0,0,5,0,10,11,3,0,4,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad4356916b41528e62278c41852082902),(334,p 0x366ad4356916b41524e62278c41852082902),(333,p 0x366ad4356916b41524e62268c41842082102)] ?_
  decide +kernel

theorem step69906 : Forces 14 118 12 [1,8,7,0,0,5,0,10,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step36847 : Forces 14 118 11 [1,8,7,0,0,5,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69902⟩, step69903⟩, True.intro⟩, step69904⟩, True.intro⟩, step69905⟩, True.intro⟩, step69906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36848 : Forces 14 118 11 [1,8,7,0,0,5,0,0,10,3,0,4,2] [] Required := by
  refine priced 10003 [(323,p 0x6cd5a86ad26d528e62678c41862083102),(322,p 0x6cd5a86ad25d524e62278c41852082902),(323,p 0x6cd5a86ad255324e61e68a41842082102)] ?_
  decide +kernel

theorem step36849 : Forces 14 118 11 [1,8,7,0,0,5,0,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step19474 : Forces 14 118 10 [1,8,7,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36844⟩, step36845⟩, True.intro⟩, step36846⟩, step36847⟩, step36848⟩, True.intro⟩, step36849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10331 : Forces 14 118 9 [1,8,7,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19474
  decide +kernel

theorem step10332 : Forces 14 118 9 [1,0,7,8,0,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step10333 : Forces 14 118 9 [1,0,7,0,8,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab51b65528e610728f1c831a3082),(1,p 0xd9ab51555120e60e728b10830e1882)] ?_
  decide +kernel

theorem step10334 : Forces 14 118 9 [1,0,7,0,0,5,8,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554841c420c3cb1483122082),(333,p 0xd9ab51554841c420c3c910830e1882)] ?_
  decide +kernel

theorem step10335 : Forces 14 118 9 [1,0,7,0,0,5,0,8,0,3,0,4,2] [] Required := by
  refine priced 10001 [(185,p 0xd9ab51b35282e51cc5511c831a3082),(216,p 0xd9ab51b35282a51cc44f18831a3082),(108,p 0xd9ab51529282641cc3cd1483122082),(386,p 0xd9ab51529282641cc3cd1083122082),(108,p 0xd9ab51529282241cc3cd1083122082),(232,p 0xd9ab51529282241cc3cb10830e1882)] ?_
  decide +kernel

theorem step10336 : Forces 14 118 9 [1,0,7,0,0,5,0,0,8,3,0,4,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a4baa51cc44f1883162882),(4,p 0xd9ab50d5a4baa49cc44f1883162882),(1,p 0xd9ab50d5a4baa49cc44b1483122082)] ?_
  decide +kernel

theorem step10337 : Forces 14 118 9 [1,0,7,0,0,5,0,0,0,3,8,4,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4439 : Forces 14 118 8 [1,0,7,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step10330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10331⟩, True.intro⟩, step10332⟩, step10333⟩, True.intro⟩, step10334⟩, step10335⟩, step10336⟩, True.intro⟩, step10337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4440 : Forces 14 118 8 [1,0,0,7,0,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa49cc4472906962882),(1,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step4441 : Forces 14 118 8 [1,0,0,0,7,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(428,p 0x1b356a36daa51cc24e52279a3082),(61,p 0x1b356a36baa51cc24e51e79a3082),(31,p 0x1b356a36aaa49cc20e51e69a3082),(245,p 0x1b356a32aa241cc1ce51a48e1882),(336,p 0x1b356a2a9a241cc1ce51a48e1882),(948,p 0x38a1082)] ?_
  decide +kernel

theorem step4442 : Forces 14 118 8 [1,0,0,0,0,5,7,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(45,p 0x1b356a36d96838a418aa279a3082),(143,p 0x1b356a36a94838a41889e79a3082),(485,p 0x1b356a36a94838a41889e6922082),(358,p 0x1b356a2aa92838841879a4922082),(269,p 0x1b356a2a890838841879648e1882),(449,p 0x38a1082)] ?_
  decide +kernel

theorem step4443 : Forces 14 118 8 [1,0,0,0,0,5,0,7,0,3,0,4,2] [] Required := by
  refine priced 10004 [(388,p 0x1b356a366a5054a3989a269a3082),(38,p 0x1b356a2a52504c839889a4922082),(543,p 0x1b356a2a52504c839879a4922082),(39,p 0x1b356a2a52504c839879a48e1882),(116,p 0x1b356a2a525044839879a48e1882),(155,p 0x1b356a2a525044839869648e1882),(620,p 0x38a1082)] ?_
  decide +kernel

theorem step4444 : Forces 14 118 8 [1,0,0,0,0,5,0,0,7,3,0,4,2] [] Required := by
  refine priced 10001 [(123,p 0x1b356a1ab49754a39889e6962882),(679,p 0x1b356a1ab49754939889e6962882),(124,p 0x1b356a1ab49754939889a4922082),(62,p 0x1b356a1ab4954c939879a4922082),(61,p 0x1ab59344739869238e1882)] ?_
  decide +kernel

theorem step4445 : Forces 14 118 8 [1,0,0,0,0,5,0,0,0,3,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d754939889e6962882),(2,p 0x5554c839879a4922082),(2,p 0x4d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2017 : Forces 14 118 7 [1,0,0,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step4437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4438⟩, step4439⟩, step4440⟩, step4441⟩, True.intro⟩, step4442⟩, step4443⟩, step4444⟩, True.intro⟩, step4445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1127 : Forces 14 118 6 [1,0,0,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine advance 11 13 ?_ step2017
  decide +kernel

end Pure14L118
