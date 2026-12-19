import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10228 : Forces 14 118 9 [1,4,0,0,0,6,0,0,0,3,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36602 : Forces 14 118 11 [1,4,8,0,0,6,0,0,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step36603 : Forces 14 118 11 [1,4,8,10,0,6,0,0,0,3,0,7,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step36604 : Forces 14 118 11 [1,4,8,0,10,6,0,0,0,3,0,7,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a8daea94730839478c41862083102),(555,p 0x6cd5a8baa890730739458841842082102),(278,p 0x172d6a2a89e39cc),(555,p 0x2239ce)] ?_
  decide +kernel

theorem step36605 : Forces 14 118 11 [1,4,8,0,0,6,10,0,0,3,0,7,2] [] Required := by
  refine priced 10001 [(465,p 0x6cd5a8dae520e29062278c41862083102),(233,p 0x6cd5a8baa4a0e21061e58841842082102),(465,p 0x6cd5a8aaa420e21061e58841842082102),(465,p 0x2e5ad455121071a2108),(232,p 0x4c8420294a)] ?_
  decide +kernel

theorem step69409 : Forces 14 118 12 [1,4,8,0,0,6,0,10,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69410 : Forces 14 118 12 [1,4,8,11,0,6,0,10,0,3,0,7,2] [] Required := by
  refine priced 10002 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(416,p 0xd9ab51729282a41cc3c62902946),(417,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step169013 : Forces 14 118 15 [1,4,8,0,11,6,0,10,0,3,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169014 : Forces 14 118 15 [1,4,8,14,11,6,0,10,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177949 : Forces 14 118 16 [1,4,8,0,11,6,14,10,0,3,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177950 : Forces 14 118 16 [1,4,8,15,11,6,14,10,0,3,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step183562 : Forces 14 118 17 [1,4,8,0,11,6,14,10,15,3,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183563 : Forces 14 118 17 [1,4,8,16,11,6,14,10,15,3,0,7,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step183564 : Forces 14 118 17 [1,4,8,0,11,6,14,10,15,3,16,7,2] [] Required := by
  refine collision 7 9 10 13 25 ?_
  decide +kernel

theorem step177951 : Forces 14 118 16 [1,4,8,0,11,6,14,10,15,3,0,7,2] [] Required := by
  refine splitGap ?_ step183562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177952 : Forces 14 118 16 [1,4,8,0,11,6,14,10,0,3,15,7,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step169015 : Forces 14 118 15 [1,4,8,0,11,6,14,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step177949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177951⟩, True.intro⟩, step177952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169016 : Forces 14 118 15 [1,4,8,0,11,6,0,10,14,3,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step169017 : Forces 14 118 15 [1,4,8,0,11,6,0,10,0,3,14,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step151566 : Forces 14 118 14 [1,4,8,0,11,6,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step169013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169014⟩, True.intro⟩, True.intro⟩, step169015⟩, True.intro⟩, step169016⟩, True.intro⟩, step169017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115783 : Forces 14 118 13 [1,4,8,0,11,6,0,10,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step151566
  decide +kernel

theorem step69411 : Forces 14 118 12 [1,4,8,0,11,6,0,10,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step115783
  decide +kernel

theorem step69412 : Forces 14 118 12 [1,4,8,0,0,6,11,10,0,3,0,7,2] [] Required := by
  refine priced 10002 [(392,p 0x366ad46cb4a0524e29262278c41862083102),(196,p 0x1b356a2e525025271e58841842082102),(785,p 0xd9ab51529281e58841842082102),(980,p 0x94a4294a)] ?_
  decide +kernel

theorem step69413 : Forces 14 118 12 [1,4,8,0,0,6,0,10,11,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step69414 : Forces 14 118 12 [1,4,8,0,0,6,0,10,0,3,11,7,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941120e61a58841842082102),(833,p 0x2a52504483986922106),(3333,p 0x294a)] ?_
  decide +kernel

theorem step36606 : Forces 14 118 11 [1,4,8,0,0,6,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69410⟩, step69411⟩, True.intro⟩, step69412⟩, True.intro⟩, step69413⟩, True.intro⟩, step69414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36607 : Forces 14 118 11 [1,4,8,0,0,6,0,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step36608 : Forces 14 118 11 [1,4,8,0,0,6,0,0,0,3,10,7,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step19380 : Forces 14 118 10 [1,4,8,0,0,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36603⟩, step36604⟩, True.intro⟩, step36605⟩, step36606⟩, step36607⟩, True.intro⟩, step36608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10229 : Forces 14 118 9 [1,4,8,0,0,6,0,0,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19380
  decide +kernel

theorem step10230 : Forces 14 118 9 [1,4,0,8,0,6,0,0,0,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step36609 : Forces 14 118 11 [1,4,0,0,8,6,0,0,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step36610 : Forces 14 118 11 [1,4,10,0,8,6,0,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step36611 : Forces 14 118 11 [1,4,0,10,8,6,0,0,0,3,0,7,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(370,p 0x6cd5a8baa890730839439c82c418820c2)] ?_
  decide +kernel

theorem step69415 : Forces 14 118 12 [1,4,0,0,8,6,10,0,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69416 : Forces 14 118 12 [1,4,11,0,8,6,10,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69417 : Forces 14 118 12 [1,4,0,11,8,6,10,0,0,3,0,7,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a36c94838a418420a34618830c2),(1,p 0x1b356a36b94838a418420a34518828c2),(3,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(1,p 0x1b356a36a948388418420a2c418820c2),(1,p 0x1b356a2ea948388418420a2c418820c2),(3,p 0xd9ab51554841c420c24418820c2),(1,p 0xd9ab51554841c420c24318818c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step115784 : Forces 14 118 13 [1,4,0,0,8,6,10,11,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115785 : Forces 14 118 13 [1,4,12,0,8,6,10,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step115786 : Forces 14 118 13 [1,4,0,12,8,6,10,11,0,3,0,7,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step115787 : Forces 14 118 13 [1,4,0,0,8,6,10,11,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115788 : Forces 14 118 13 [1,4,0,0,8,6,10,11,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step69418 : Forces 14 118 12 [1,4,0,0,8,6,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115785⟩, step115786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115787⟩, True.intro⟩, step115788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69419 : Forces 14 118 12 [1,4,0,0,8,6,10,0,11,3,0,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69420 : Forces 14 118 12 [1,4,0,0,8,6,10,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step36612 : Forces 14 118 11 [1,4,0,0,8,6,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69416⟩, step69417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69418⟩, step69419⟩, True.intro⟩, step69420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69421 : Forces 14 118 12 [1,4,0,0,8,6,0,10,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step115789 : Forces 14 118 13 [1,4,11,0,8,6,0,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115790 : Forces 14 118 13 [1,4,11,12,8,6,0,10,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151567 : Forces 14 118 14 [1,4,11,0,8,6,12,10,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151568 : Forces 14 118 14 [1,4,11,13,8,6,12,10,0,3,0,7,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step151569 : Forces 14 118 14 [1,4,11,0,8,6,12,10,13,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151570 : Forces 14 118 14 [1,4,11,0,8,6,12,10,0,3,13,7,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step115791 : Forces 14 118 13 [1,4,11,0,8,6,12,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151569⟩, True.intro⟩, step151570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115792 : Forces 14 118 13 [1,4,11,0,8,6,0,10,12,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115793 : Forces 14 118 13 [1,4,11,0,8,6,0,10,0,3,12,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69422 : Forces 14 118 12 [1,4,11,0,8,6,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115790⟩, True.intro⟩, True.intro⟩, step115791⟩, True.intro⟩, step115792⟩, True.intro⟩, step115793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69423 : Forces 14 118 12 [1,4,0,11,8,6,0,10,0,3,0,7,2] [] Required := by
  refine priced 9998 [(278,p 0x366ad46cb4a0a92730839441c834618830c2),(555,p 0x366ad46cb4a0a92730839439c834518828c2),(278,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step115794 : Forces 14 118 13 [1,4,0,0,8,6,11,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115795 : Forces 14 118 13 [1,4,12,0,8,6,11,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step115796 : Forces 14 118 13 [1,4,0,12,8,6,11,10,0,3,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49c524c34618830c2),(833,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step115797 : Forces 14 118 13 [1,4,0,0,8,6,11,10,12,3,0,7,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step115798 : Forces 14 118 13 [1,4,0,0,8,6,11,10,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step69424 : Forces 14 118 12 [1,4,0,0,8,6,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115795⟩, step115796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115797⟩, True.intro⟩, step115798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69425 : Forces 14 118 12 [1,4,0,0,8,6,0,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69426 : Forces 14 118 12 [1,4,0,0,8,6,0,10,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step36613 : Forces 14 118 11 [1,4,0,0,8,6,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69422⟩, step69423⟩, True.intro⟩, True.intro⟩, step69424⟩, True.intro⟩, step69425⟩, True.intro⟩, step69426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36614 : Forces 14 118 11 [1,4,0,0,8,6,0,0,10,3,0,7,2] [] Required := by
  refine priced 5002 [(79,p 0x6cd5a86ad26d728e614728f34618830c2),(356,p 0x6cd5a86ad25d524e610728f34518828c2),(59,p 0x6cd5a85ad24d11ce60e72891c318818c2)] ?_
  decide +kernel

theorem step36615 : Forces 14 118 11 [1,4,0,0,8,6,0,0,0,3,10,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b5d520e610728f34518828c2),(1,p 0x154511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step19381 : Forces 14 118 10 [1,4,0,0,8,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36610⟩, step36611⟩, True.intro⟩, True.intro⟩, step36612⟩, step36613⟩, step36614⟩, True.intro⟩, step36615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10231 : Forces 14 118 9 [1,4,0,0,8,6,0,0,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19381
  decide +kernel

theorem step36616 : Forces 14 118 11 [1,4,0,0,0,6,8,0,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step36617 : Forces 14 118 11 [1,4,10,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step36618 : Forces 14 118 11 [1,4,0,10,0,6,8,0,0,3,0,7,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8dae520e290622394834618830c2),(1,p 0x6cd5a8dae520e290622394834518828c2),(2,p 0x6cd5a8baa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step69427 : Forces 14 118 12 [1,4,0,0,10,6,8,0,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69428 : Forces 14 118 12 [1,4,11,0,10,6,8,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69429 : Forces 14 118 12 [1,4,0,11,10,6,8,0,0,3,0,7,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a36c94838a418420a34618830c2),(1,p 0x1b356a36b94838a418420a34518828c2),(3,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(1,p 0x1b356a36a948388418420a2c418820c2),(1,p 0x1b356a2ea948388418420a2c418820c2),(3,p 0xd9ab51554841c420c24418820c2),(1,p 0xd9ab51554841c420c24318818c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step115799 : Forces 14 118 13 [1,4,0,0,10,6,8,11,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115800 : Forces 14 118 13 [1,4,12,0,10,6,8,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step115801 : Forces 14 118 13 [1,4,0,12,10,6,8,11,0,3,0,7,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step115802 : Forces 14 118 13 [1,4,0,0,10,6,8,11,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115803 : Forces 14 118 13 [1,4,0,0,10,6,8,11,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step69430 : Forces 14 118 12 [1,4,0,0,10,6,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115800⟩, step115801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115802⟩, True.intro⟩, step115803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69431 : Forces 14 118 12 [1,4,0,0,10,6,8,0,11,3,0,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69432 : Forces 14 118 12 [1,4,0,0,10,6,8,0,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step36619 : Forces 14 118 11 [1,4,0,0,10,6,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69428⟩, step69429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69430⟩, step69431⟩, True.intro⟩, step69432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69433 : Forces 14 118 12 [1,4,0,0,0,6,8,10,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step115804 : Forces 14 118 13 [1,4,11,0,0,6,8,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step115805 : Forces 14 118 13 [1,4,11,12,0,6,8,10,0,3,0,7,2] [] Required := by
  refine priced 10000 [(385,p 0x1b356a32525029271493111ca40c51852882942),(192,p 0x366ad454a4a0524e25261e3148),(961,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step115806 : Forces 14 118 13 [1,4,11,0,12,6,8,10,0,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step115807 : Forces 14 118 13 [1,4,11,0,0,6,8,10,12,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115808 : Forces 14 118 13 [1,4,11,0,0,6,8,10,0,3,12,7,2] [] Required := by
  refine collision 5 8 9 13 24 ?_
  decide +kernel

theorem step69434 : Forces 14 118 12 [1,4,11,0,0,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115805⟩, step115806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115807⟩, True.intro⟩, step115808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69435 : Forces 14 118 12 [1,4,0,11,0,6,8,10,0,3,0,7,2] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69436 : Forces 14 118 12 [1,4,0,0,11,6,8,10,0,3,0,7,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad46cd4a05a4e29261492913c618830c2),(392,p 0xd9ab517292814938d24418820c2),(785,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step69437 : Forces 14 118 12 [1,4,0,0,0,6,8,10,11,3,0,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69438 : Forces 14 118 12 [1,4,0,0,0,6,8,10,0,3,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step36620 : Forces 14 118 11 [1,4,0,0,0,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69434⟩, step69435⟩, step69436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69437⟩, True.intro⟩, step69438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36621 : Forces 14 118 11 [1,4,0,0,0,6,8,0,10,3,0,7,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36622 : Forces 14 118 11 [1,4,0,0,0,6,8,0,0,3,10,7,2] [] Required := by
  refine priced 10000 [(333,p 0x1b54a41c420c44f24418820c2),(667,p 0x1754941c420c3cd24418820c2),(333,p 0x174c841c420c3cd24418820c2),(334,p 0x154c841c420c3cb1c318818c2),(333,p 0xaa2420e3cb1c318818c2)] ?_
  decide +kernel

theorem step19382 : Forces 14 118 10 [1,4,0,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36617⟩, step36618⟩, step36619⟩, True.intro⟩, True.intro⟩, step36620⟩, step36621⟩, True.intro⟩, step36622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10232 : Forces 14 118 9 [1,4,0,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19382
  decide +kernel

theorem step36623 : Forces 14 118 11 [1,4,0,0,0,6,0,8,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step69439 : Forces 14 118 12 [1,4,10,0,0,6,0,8,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69440 : Forces 14 118 12 [1,4,10,11,0,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step115809 : Forces 14 118 13 [1,4,10,0,11,6,0,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115810 : Forces 14 118 13 [1,4,10,12,11,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151571 : Forces 14 118 14 [1,4,10,0,11,6,12,8,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151572 : Forces 14 118 14 [1,4,10,13,11,6,12,8,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step151573 : Forces 14 118 14 [1,4,10,0,11,6,12,8,13,3,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0x1b356a1ab48b5a078c41852082902),(323,p 0x1b356a1ab48b5a068a41852082902),(322,p 0x5ad6)] ?_
  decide +kernel

theorem step151574 : Forces 14 118 14 [1,4,10,0,11,6,12,8,0,3,13,7,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step115811 : Forces 14 118 13 [1,4,10,0,11,6,12,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151573⟩, True.intro⟩, step151574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115812 : Forces 14 118 13 [1,4,10,0,11,6,0,8,12,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115813 : Forces 14 118 13 [1,4,10,0,11,6,0,8,0,3,12,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step69441 : Forces 14 118 12 [1,4,10,0,11,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115810⟩, True.intro⟩, True.intro⟩, step115811⟩, True.intro⟩, step115812⟩, True.intro⟩, step115813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115814 : Forces 14 118 13 [1,4,10,0,0,6,11,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step115815 : Forces 14 118 13 [1,4,10,12,0,6,11,8,0,3,0,7,2] [] Required := by
  refine priced 10000 [(385,p 0x1b356a32525029271493111ca40c51852882942),(192,p 0x366ad454a4a0524e25261e3148),(961,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step151575 : Forces 14 118 14 [1,4,10,0,12,6,11,8,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151576 : Forces 14 118 14 [1,4,10,13,12,6,11,8,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step151577 : Forces 14 118 14 [1,4,10,0,12,6,11,8,13,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a468a41852082902),(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step151578 : Forces 14 118 14 [1,4,10,0,12,6,11,8,0,3,13,7,2] [] Required := by
  refine collision 5 8 9 13 25 ?_
  decide +kernel

theorem step115816 : Forces 14 118 13 [1,4,10,0,12,6,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151577⟩, True.intro⟩, step151578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115817 : Forces 14 118 13 [1,4,10,0,0,6,11,8,12,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115818 : Forces 14 118 13 [1,4,10,0,0,6,11,8,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step69442 : Forces 14 118 12 [1,4,10,0,0,6,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115815⟩, step115816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115817⟩, True.intro⟩, step115818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69443 : Forces 14 118 12 [1,4,10,0,0,6,0,8,11,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69444 : Forces 14 118 12 [1,4,10,0,0,6,0,8,0,3,11,7,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36624 : Forces 14 118 11 [1,4,10,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69440⟩, step69441⟩, True.intro⟩, step69442⟩, True.intro⟩, step69443⟩, True.intro⟩, step69444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36625 : Forces 14 118 11 [1,4,0,10,0,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step69445 : Forces 14 118 12 [1,4,0,0,10,6,0,8,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step69446 : Forces 14 118 12 [1,4,11,0,10,6,0,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69447 : Forces 14 118 12 [1,4,0,11,10,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 9998 [(278,p 0x366ad46cb4a0a92730839441c834618830c2),(555,p 0x366ad46cb4a0a92730839439c834518828c2),(278,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step115819 : Forces 14 118 13 [1,4,0,0,10,6,11,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115820 : Forces 14 118 13 [1,4,12,0,10,6,11,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step115821 : Forces 14 118 13 [1,4,0,12,10,6,11,8,0,3,0,7,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step115822 : Forces 14 118 13 [1,4,0,0,10,6,11,8,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115823 : Forces 14 118 13 [1,4,0,0,10,6,11,8,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step69448 : Forces 14 118 12 [1,4,0,0,10,6,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115820⟩, step115821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115822⟩, True.intro⟩, step115823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69449 : Forces 14 118 12 [1,4,0,0,10,6,0,8,11,3,0,7,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41528e610728f34518828c2),(2,p 0x366ad4356916b41524e610728f34518828c2),(1,p 0x366ad4356916b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step69450 : Forces 14 118 12 [1,4,0,0,10,6,0,8,0,3,11,7,2] [] Required := by
  refine priced 80 [(4,p 0xd96941524e610728f34518828c2),(1,p 0xd96941520e610728d34518828c2),(2,p 0xb94941120e610728d2c418820c2),(4,p 0xa94941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step36626 : Forces 14 118 11 [1,4,0,0,10,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69446⟩, step69447⟩, True.intro⟩, True.intro⟩, step69448⟩, True.intro⟩, step69449⟩, True.intro⟩, step69450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69451 : Forces 14 118 12 [1,4,0,0,0,6,10,8,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step69452 : Forces 14 118 12 [1,4,11,0,0,6,10,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69453 : Forces 14 118 12 [1,4,0,11,0,6,10,8,0,3,0,7,2] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69454 : Forces 14 118 12 [1,4,0,0,11,6,10,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad46cd4a05a4e29261492913c618830c2),(392,p 0xd9ab517292814938d24418820c2),(785,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step69455 : Forces 14 118 12 [1,4,0,0,0,6,10,8,11,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step69456 : Forces 14 118 12 [1,4,0,0,0,6,10,8,0,3,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step36627 : Forces 14 118 11 [1,4,0,0,0,6,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69452⟩, step69453⟩, step69454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69455⟩, True.intro⟩, step69456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36628 : Forces 14 118 11 [1,4,0,0,0,6,0,8,10,3,0,7,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36629 : Forces 14 118 11 [1,4,0,0,0,6,0,8,0,3,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19383 : Forces 14 118 10 [1,4,0,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36624⟩, step36625⟩, step36626⟩, True.intro⟩, step36627⟩, True.intro⟩, step36628⟩, True.intro⟩, step36629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10233 : Forces 14 118 9 [1,4,0,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19383
  decide +kernel

theorem step10234 : Forces 14 118 9 [1,4,0,0,0,6,0,0,8,3,0,7,2] [] Required := by
  refine priced 10001 [(90,p 0xd9ab50d5a4dae51cc54f34618830c2),(90,p 0xd9ab50d5a4baa51cc44f34518828c2),(631,p 0xd9ab50d5a4baa49cc44f34518828c2),(180,p 0xd9ab50d5a4aa649cc3cb24418820c2),(180,p 0x739c18c6)] ?_
  decide +kernel

theorem step10235 : Forces 14 118 9 [1,4,0,0,0,6,0,0,0,3,8,7,2] [] Required := by
  refine priced 10002 [(517,p 0x36baa49cc44f34518828c2),(62,p 0x2eaa641cc44f2c518828c2),(27,p 0x2eaa641cc3cd2c518828c2),(418,p 0x2eaa641cc3cd24418820c2),(27,p 0x2e9a639cc3cd24418820c2),(10,p 0x269a239cc34d1c318818c2),(99,p 0x269a239cc34b1c318818c2),(275,p 0x269a239cc3491c318818c2),(10,p 0x9a641ce3491c318818c2),(79,p 0x4d320e71a48e18c4),(10,p 0x4d120e71648e18c4),(179,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step4364 : Forces 14 118 8 [1,4,0,0,0,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step10228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10229⟩, step10230⟩, step10231⟩, True.intro⟩, step10232⟩, step10233⟩, step10234⟩, True.intro⟩, step10235⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
