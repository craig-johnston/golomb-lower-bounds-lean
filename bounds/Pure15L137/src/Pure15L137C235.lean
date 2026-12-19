import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6474 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15139 : Forces 15 137 12 [1,3,10,0,0,8,0,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step15140 : Forces 15 137 12 [1,3,10,11,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a9273111ca40c51852882942),(1,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step15141 : Forces 15 137 12 [1,3,10,0,11,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d5cb4a0992730839468a41852082902),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step26893 : Forces 15 137 13 [1,3,10,0,0,8,11,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step26894 : Forces 15 137 13 [1,3,10,12,0,8,11,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ceb25a5029271293111ca40c51852882942),(1,p 0x74e62cbae525025271e3148)] ?_
  decide +kernel

theorem step26895 : Forces 15 137 13 [1,3,10,0,12,8,11,9,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step26896 : Forces 15 137 13 [1,3,10,0,0,8,11,9,12,0,6,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x74e62ce98a48b5205a8e29462678c41862083102),(2,p 0x1d398b2e5a9229482268841842082102),(3,p 0x1d398b2e5a9229481e58841842082102),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step26897 : Forces 15 137 13 [1,3,10,0,0,8,11,9,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step26898 : Forces 15 137 13 [1,3,10,0,0,8,11,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15142 : Forces 15 137 12 [1,3,10,0,0,8,11,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26894⟩, step26895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26896⟩, step26897⟩, True.intro⟩, step26898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26899 : Forces 15 137 13 [1,3,10,0,0,8,0,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step26900 : Forces 15 137 13 [1,3,10,12,0,8,0,9,11,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step26901 : Forces 15 137 13 [1,3,10,0,12,8,0,9,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26902 : Forces 15 137 13 [1,3,10,0,0,8,12,9,11,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26903 : Forces 15 137 13 [1,3,10,0,0,8,0,9,11,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49524e62268a41852082902),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step26904 : Forces 15 137 13 [1,3,10,0,0,8,0,9,11,0,6,12,5,2] [] Required := by
  refine priced 10000 [(1304,p 0x172d4914a41320e61e68841842082102),(435,p 0x2e52924473986922106),(435,p 0xb94a48739c6922106),(435,p 0x2a52921ce71a2108)] ?_
  decide +kernel

theorem step15143 : Forces 15 137 12 [1,3,10,0,0,8,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26900⟩, step26901⟩, True.intro⟩, step26902⟩, True.intro⟩, True.intro⟩, step26903⟩, True.intro⟩, step26904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15144 : Forces 15 137 12 [1,3,10,0,0,8,0,9,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step15145 : Forces 15 137 12 [1,3,10,0,0,8,0,9,0,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3ac96941524e62278c41862083102),(593,p 0x3ac96941524e62278c41852082902),(36,p 0x3ac96941524e62268c41852082902),(13,p 0x36b96941524e62268c41852082902),(73,p 0x2eb94941320e61e68a41842082102),(131,p 0x2eb94941320e61e68841842082102),(74,p 0x2eb92941320e61e58841842082102),(122,p 0x2ea9294111ce61a48841842082102),(352,p 0x2aa9294111ce61a2108),(24,p 0x2a992940739c294a),(148,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step6475 : Forces 15 137 11 [1,3,10,0,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15140⟩, step15141⟩, True.intro⟩, step15142⟩, True.intro⟩, step15143⟩, step15144⟩, True.intro⟩, step15145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6476 : Forces 15 137 11 [1,3,0,10,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15146 : Forces 15 137 12 [1,3,0,0,10,8,0,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26905 : Forces 15 137 13 [1,3,11,0,10,8,0,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step26906 : Forces 15 137 13 [1,3,11,12,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step34303 : Forces 15 137 14 [1,3,11,0,10,8,12,9,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34304 : Forces 15 137 14 [1,3,11,13,10,8,12,9,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c),(2,p 0xe9cc5975ca4a04a4e),(2,p 0xe630aaa4a50)] ?_
  decide +kernel

theorem step41874 : Forces 15 137 17 [1,3,11,0,10,8,12,9,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41875 : Forces 15 137 17 [1,3,11,16,10,8,12,9,13,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step41876 : Forces 15 137 17 [1,3,11,0,10,8,12,9,13,16,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step41877 : Forces 15 137 17 [1,3,11,0,10,8,12,9,13,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step40164 : Forces 15 137 16 [1,3,11,0,10,8,12,9,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41876⟩, True.intro⟩, step41877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38130 : Forces 15 137 15 [1,3,11,0,10,8,12,9,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40164
  decide +kernel

theorem step34305 : Forces 15 137 14 [1,3,11,0,10,8,12,9,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38130
  decide +kernel

theorem step34306 : Forces 15 137 14 [1,3,11,0,10,8,12,9,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step34307 : Forces 15 137 14 [1,3,11,0,10,8,12,9,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26907 : Forces 15 137 13 [1,3,11,0,10,8,12,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34305⟩, step34306⟩, True.intro⟩, step34307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34308 : Forces 15 137 14 [1,3,11,0,10,8,0,9,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34309 : Forces 15 137 14 [1,3,11,13,10,8,0,9,12,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34310 : Forces 15 137 14 [1,3,11,0,10,8,13,9,12,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34311 : Forces 15 137 14 [1,3,11,0,10,8,0,9,12,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34312 : Forces 15 137 14 [1,3,11,0,10,8,0,9,12,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26908 : Forces 15 137 13 [1,3,11,0,10,8,0,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34309⟩, True.intro⟩, True.intro⟩, step34310⟩, True.intro⟩, True.intro⟩, step34311⟩, True.intro⟩, step34312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26909 : Forces 15 137 13 [1,3,11,0,10,8,0,9,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26910 : Forces 15 137 13 [1,3,11,0,10,8,0,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15147 : Forces 15 137 12 [1,3,11,0,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26906⟩, True.intro⟩, True.intro⟩, step26907⟩, True.intro⟩, step26908⟩, step26909⟩, True.intro⟩, step26910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15148 : Forces 15 137 12 [1,3,0,11,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0x74e62cbae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step26911 : Forces 15 137 13 [1,3,0,0,10,8,11,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34313 : Forces 15 137 14 [1,3,12,0,10,8,11,9,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34314 : Forces 15 137 14 [1,3,12,13,10,8,11,9,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step38131 : Forces 15 137 15 [1,3,12,0,10,8,11,9,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38132 : Forces 15 137 15 [1,3,12,14,10,8,11,9,13,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step38133 : Forces 15 137 15 [1,3,12,0,10,8,11,9,13,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38134 : Forces 15 137 15 [1,3,12,0,10,8,11,9,13,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step34315 : Forces 15 137 14 [1,3,12,0,10,8,11,9,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38133⟩, True.intro⟩, step38134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34316 : Forces 15 137 14 [1,3,12,0,10,8,11,9,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34317 : Forces 15 137 14 [1,3,12,0,10,8,11,9,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26912 : Forces 15 137 13 [1,3,12,0,10,8,11,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34315⟩, step34316⟩, True.intro⟩, step34317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26913 : Forces 15 137 13 [1,3,0,12,10,8,11,9,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731675d2d2816938a4984a4a34618830c2),(91,p 0x3a73167592d281693894984a4a34618830c2),(91,p 0x1d398b3ac96940a49c4a4c34518828c2),(363,p 0x1d398b3ab96940949c4a4c2c518828c2),(91,p 0xe9cc5975ca4a04a4e24418820c2),(273,p 0xe9cc5975c94a04a4e24418820c2),(91,p 0xe9cc5975c94a04a4e24318818c2)] ?_
  decide +kernel

theorem step34318 : Forces 15 137 14 [1,3,0,0,10,8,11,9,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38135 : Forces 15 137 15 [1,3,13,0,10,8,11,9,12,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38136 : Forces 15 137 15 [1,3,13,14,10,8,11,9,12,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step38137 : Forces 15 137 15 [1,3,13,0,10,8,11,9,12,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38138 : Forces 15 137 15 [1,3,13,0,10,8,11,9,12,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step34319 : Forces 15 137 14 [1,3,13,0,10,8,11,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38137⟩, True.intro⟩, step38138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34320 : Forces 15 137 14 [1,3,0,13,10,8,11,9,12,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34321 : Forces 15 137 14 [1,3,0,0,10,8,11,9,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34322 : Forces 15 137 14 [1,3,0,0,10,8,11,9,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26914 : Forces 15 137 13 [1,3,0,0,10,8,11,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34319⟩, step34320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34321⟩, True.intro⟩, step34322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26915 : Forces 15 137 13 [1,3,0,0,10,8,11,9,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26916 : Forces 15 137 13 [1,3,0,0,10,8,11,9,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15149 : Forces 15 137 12 [1,3,0,0,10,8,11,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26912⟩, step26913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26914⟩, step26915⟩, True.intro⟩, step26916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26917 : Forces 15 137 13 [1,3,0,0,10,8,0,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34323 : Forces 15 137 14 [1,3,12,0,10,8,0,9,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34324 : Forces 15 137 14 [1,3,12,13,10,8,0,9,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38139 : Forces 15 137 15 [1,3,12,0,10,8,13,9,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38140 : Forces 15 137 15 [1,3,12,14,10,8,13,9,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step38141 : Forces 15 137 15 [1,3,12,0,10,8,13,9,11,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38142 : Forces 15 137 15 [1,3,12,0,10,8,13,9,11,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34325 : Forces 15 137 14 [1,3,12,0,10,8,13,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38141⟩, True.intro⟩, step38142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34326 : Forces 15 137 14 [1,3,12,0,10,8,0,9,11,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34327 : Forces 15 137 14 [1,3,12,0,10,8,0,9,11,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26918 : Forces 15 137 13 [1,3,12,0,10,8,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34324⟩, True.intro⟩, True.intro⟩, step34325⟩, True.intro⟩, True.intro⟩, step34326⟩, True.intro⟩, step34327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26919 : Forces 15 137 13 [1,3,0,12,10,8,0,9,11,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step26920 : Forces 15 137 13 [1,3,0,0,10,8,12,9,11,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step26921 : Forces 15 137 13 [1,3,0,0,10,8,0,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26922 : Forces 15 137 13 [1,3,0,0,10,8,0,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15150 : Forces 15 137 12 [1,3,0,0,10,8,0,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26918⟩, step26919⟩, True.intro⟩, True.intro⟩, step26920⟩, True.intro⟩, True.intro⟩, step26921⟩, True.intro⟩, step26922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15151 : Forces 15 137 12 [1,3,0,0,10,8,0,9,0,11,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step15152 : Forces 15 137 12 [1,3,0,0,10,8,0,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6477 : Forces 15 137 11 [1,3,0,0,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15147⟩, step15148⟩, True.intro⟩, True.intro⟩, step15149⟩, True.intro⟩, step15150⟩, step15151⟩, True.intro⟩, step15152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15153 : Forces 15 137 12 [1,3,0,0,0,8,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step26923 : Forces 15 137 13 [1,3,11,0,0,8,10,9,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step26924 : Forces 15 137 13 [1,3,11,12,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step34328 : Forces 15 137 14 [1,3,11,0,12,8,10,9,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34329 : Forces 15 137 14 [1,3,11,13,12,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step41878 : Forces 15 137 17 [1,3,11,0,12,8,10,9,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41879 : Forces 15 137 17 [1,3,11,16,12,8,10,9,13,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step41880 : Forces 15 137 17 [1,3,11,0,12,8,10,9,13,16,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step41881 : Forces 15 137 17 [1,3,11,0,12,8,10,9,13,0,6,16,5,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step40165 : Forces 15 137 16 [1,3,11,0,12,8,10,9,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41880⟩, True.intro⟩, step41881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38143 : Forces 15 137 15 [1,3,11,0,12,8,10,9,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40165
  decide +kernel

theorem step34330 : Forces 15 137 14 [1,3,11,0,12,8,10,9,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38143
  decide +kernel

theorem step34331 : Forces 15 137 14 [1,3,11,0,12,8,10,9,0,13,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34332 : Forces 15 137 14 [1,3,11,0,12,8,10,9,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26925 : Forces 15 137 13 [1,3,11,0,12,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34330⟩, step34331⟩, True.intro⟩, step34332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26926 : Forces 15 137 13 [1,3,11,0,0,8,10,9,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step26927 : Forces 15 137 13 [1,3,11,0,0,8,10,9,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step26928 : Forces 15 137 13 [1,3,11,0,0,8,10,9,0,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15154 : Forces 15 137 12 [1,3,11,0,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26924⟩, step26925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26926⟩, step26927⟩, True.intro⟩, step26928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15155 : Forces 15 137 12 [1,3,0,11,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0524e252622394834518828c2),(1,p 0x74e62cbae525025271e314824418820c2)] ?_
  decide +kernel

theorem step15156 : Forces 15 137 12 [1,3,0,0,11,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step15157 : Forces 15 137 12 [1,3,0,0,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15158 : Forces 15 137 12 [1,3,0,0,0,8,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(172,p 0xe9cc58e628b96940a49c4a4c44d2c418820c2)] ?_
  decide +kernel

theorem step15159 : Forces 15 137 12 [1,3,0,0,0,8,10,9,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6478 : Forces 15 137 11 [1,3,0,0,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15154⟩, step15155⟩, step15156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15157⟩, step15158⟩, True.intro⟩, step15159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15160 : Forces 15 137 12 [1,3,0,0,0,8,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step26929 : Forces 15 137 13 [1,3,11,0,0,8,0,9,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step26930 : Forces 15 137 13 [1,3,11,12,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34333 : Forces 15 137 14 [1,3,11,0,12,8,0,9,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34334 : Forces 15 137 14 [1,3,11,13,12,8,0,9,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41882 : Forces 15 137 17 [1,3,11,0,12,8,13,9,10,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41883 : Forces 15 137 17 [1,3,11,16,12,8,13,9,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step41884 : Forces 15 137 17 [1,3,11,0,12,8,13,9,10,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41885 : Forces 15 137 17 [1,3,11,0,12,8,13,9,10,0,6,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step40166 : Forces 15 137 16 [1,3,11,0,12,8,13,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41884⟩, True.intro⟩, step41885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38144 : Forces 15 137 15 [1,3,11,0,12,8,13,9,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40166
  decide +kernel

theorem step34335 : Forces 15 137 14 [1,3,11,0,12,8,13,9,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38144
  decide +kernel

theorem step34336 : Forces 15 137 14 [1,3,11,0,12,8,0,9,10,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34337 : Forces 15 137 14 [1,3,11,0,12,8,0,9,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26931 : Forces 15 137 13 [1,3,11,0,12,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34334⟩, True.intro⟩, True.intro⟩, step34335⟩, True.intro⟩, True.intro⟩, step34336⟩, True.intro⟩, step34337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26932 : Forces 15 137 13 [1,3,11,0,0,8,12,9,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step26933 : Forces 15 137 13 [1,3,11,0,0,8,0,9,10,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49524e62268a41852082902),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step26934 : Forces 15 137 13 [1,3,11,0,0,8,0,9,10,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15161 : Forces 15 137 12 [1,3,11,0,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26930⟩, step26931⟩, True.intro⟩, step26932⟩, True.intro⟩, True.intro⟩, step26933⟩, True.intro⟩, step26934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15162 : Forces 15 137 12 [1,3,0,11,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step15163 : Forces 15 137 12 [1,3,0,0,11,8,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step15164 : Forces 15 137 12 [1,3,0,0,0,8,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step15165 : Forces 15 137 12 [1,3,0,0,0,8,0,9,10,11,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892e51cc4cf34618830c2),(91,p 0x74e62c731431892e49cc4cf34618830c2),(91,p 0x74e62c731431892a49cc44f34518828c2),(363,p 0x3a7316398a2649cc44d2c518828c2),(91,p 0x1d398b2641cc3cd24418820c2),(273,p 0x1d398b2641cc3cb24418820c2),(91,p 0x1d398b2641cc3cb24318818c2)] ?_
  decide +kernel

theorem step15166 : Forces 15 137 12 [1,3,0,0,0,8,0,9,10,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x1729492239cc34b1c318818c2)] ?_
  decide +kernel

theorem step6479 : Forces 15 137 11 [1,3,0,0,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15161⟩, step15162⟩, step15163⟩, True.intro⟩, step15164⟩, True.intro⟩, True.intro⟩, step15165⟩, True.intro⟩, step15166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6480 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step6481 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x75729282641cc3cd24418820c2),(1111,p 0x5d729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step2648 : Forces 15 137 10 [1,3,0,0,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6475⟩, step6476⟩, step6477⟩, True.intro⟩, step6478⟩, True.intro⟩, step6479⟩, step6480⟩, True.intro⟩, step6481⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
