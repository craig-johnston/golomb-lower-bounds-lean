import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33086 : Forces 14 118 11 [1,3,0,8,0,0,0,0,9,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa9a2394834518828c2),(2,p 0x6cd5a8aa689e314824418820c2),(2,p 0x356b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step33087 : Forces 14 118 11 [1,3,10,8,0,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x6cd5a86ad25d54d11ca40c51852882942),(513,p 0x6cd5a86ad25554cf18a40a51852882942),(256,p 0x2d6b2689a294a)] ?_
  decide +kernel

theorem step33088 : Forces 14 118 11 [1,3,0,8,10,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step63144 : Forces 14 118 12 [1,3,0,8,0,10,0,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step63145 : Forces 14 118 12 [1,3,11,8,0,10,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63146 : Forces 14 118 12 [1,3,0,8,11,10,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step63147 : Forces 14 118 12 [1,3,0,8,0,10,11,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step109688 : Forces 14 118 13 [1,3,0,8,0,10,0,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109689 : Forces 14 118 13 [1,3,12,8,0,10,0,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109690 : Forces 14 118 13 [1,3,0,8,12,10,0,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step148603 : Forces 14 118 14 [1,3,0,8,0,10,12,11,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148604 : Forces 14 118 14 [1,3,13,8,0,10,12,11,9,6,0,5,2] [] Required := by
  refine priced 9997 [(345,p 0x366ad4356918b4111ca40c51862883142),(689,p 0x1b356a1ab48f18a40a51852882942)] ?_
  decide +kernel

theorem step148605 : Forces 14 118 14 [1,3,0,8,13,10,12,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step148606 : Forces 14 118 14 [1,3,0,8,0,10,12,11,9,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109691 : Forces 14 118 13 [1,3,0,8,0,10,12,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step148603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148604⟩, True.intro⟩, step148605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109692 : Forces 14 118 13 [1,3,0,8,0,10,0,11,9,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63148 : Forces 14 118 12 [1,3,0,8,0,10,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step109688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109689⟩, True.intro⟩, step109690⟩, True.intro⟩, step109691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63149 : Forces 14 118 12 [1,3,0,8,0,10,0,0,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33089 : Forces 14 118 11 [1,3,0,8,0,10,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63145⟩, True.intro⟩, step63146⟩, True.intro⟩, step63147⟩, step63148⟩, True.intro⟩, True.intro⟩, step63149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33090 : Forces 14 118 11 [1,3,0,8,0,0,10,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33091 : Forces 14 118 11 [1,3,0,8,0,0,0,10,9,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682aaa2394834518828c2),(527,p 0x366ad435692a99e31482c518828c2)] ?_
  decide +kernel

theorem step33092 : Forces 14 118 11 [1,3,0,8,0,0,0,0,9,6,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17598 : Forces 14 118 10 [1,3,0,8,0,0,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step33086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33087⟩, True.intro⟩, step33088⟩, step33089⟩, step33090⟩, step33091⟩, True.intro⟩, True.intro⟩, step33092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17599 : Forces 14 118 10 [1,3,0,8,0,0,0,0,0,6,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x36aa689e314824418820c2),(1111,p 0x2eaa289e314824418820c2),(1111,p 0x44739c294a)] ?_
  decide +kernel

theorem step17600 : Forces 14 118 10 [1,3,0,0,8,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step17601 : Forces 14 118 10 [1,3,9,0,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344731468a41852082902),(2,p 0x2d6b2689e318c),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step33093 : Forces 14 118 11 [1,3,0,9,8,0,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398834518828c2),(2,p 0xd9ab515553447314318824418820c2),(2,p 0xd5ac9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step33094 : Forces 14 118 11 [1,3,10,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step63150 : Forces 14 118 12 [1,3,0,9,8,10,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step63151 : Forces 14 118 12 [1,3,11,9,8,10,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step63152 : Forces 14 118 12 [1,3,0,9,8,10,11,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step109693 : Forces 14 118 13 [1,3,0,9,8,10,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109694 : Forces 14 118 13 [1,3,12,9,8,10,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148607 : Forces 14 118 14 [1,3,0,9,8,10,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148608 : Forces 14 118 14 [1,3,13,9,8,10,12,11,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step148609 : Forces 14 118 14 [1,3,0,9,8,10,12,11,13,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step148610 : Forces 14 118 14 [1,3,0,9,8,10,12,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step109695 : Forces 14 118 13 [1,3,0,9,8,10,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148609⟩, True.intro⟩, step148610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109696 : Forces 14 118 13 [1,3,0,9,8,10,0,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109697 : Forces 14 118 13 [1,3,0,9,8,10,0,11,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step63153 : Forces 14 118 12 [1,3,0,9,8,10,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109695⟩, True.intro⟩, step109696⟩, True.intro⟩, step109697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63154 : Forces 14 118 12 [1,3,0,9,8,10,0,0,11,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step63155 : Forces 14 118 12 [1,3,0,9,8,10,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33095 : Forces 14 118 11 [1,3,0,9,8,10,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63152⟩, step63153⟩, step63154⟩, True.intro⟩, step63155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33096 : Forces 14 118 11 [1,3,0,9,8,0,10,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step63156 : Forces 14 118 12 [1,3,0,9,8,0,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step63157 : Forces 14 118 12 [1,3,11,9,8,0,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step109698 : Forces 14 118 13 [1,3,0,9,8,11,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109699 : Forces 14 118 13 [1,3,12,9,8,11,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148611 : Forces 14 118 14 [1,3,0,9,8,11,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148612 : Forces 14 118 14 [1,3,13,9,8,11,12,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step148613 : Forces 14 118 14 [1,3,0,9,8,11,12,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148614 : Forces 14 118 14 [1,3,0,9,8,11,12,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step109700 : Forces 14 118 13 [1,3,0,9,8,11,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148613⟩, True.intro⟩, step148614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109701 : Forces 14 118 13 [1,3,0,9,8,11,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step109702 : Forces 14 118 13 [1,3,0,9,8,11,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63158 : Forces 14 118 12 [1,3,0,9,8,11,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109700⟩, True.intro⟩, step109701⟩, True.intro⟩, step109702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63159 : Forces 14 118 12 [1,3,0,9,8,0,11,10,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step63160 : Forces 14 118 12 [1,3,0,9,8,0,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step63161 : Forces 14 118 12 [1,3,0,9,8,0,0,10,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step33097 : Forces 14 118 11 [1,3,0,9,8,0,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63157⟩, True.intro⟩, True.intro⟩, step63158⟩, step63159⟩, True.intro⟩, step63160⟩, True.intro⟩, step63161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33098 : Forces 14 118 11 [1,3,0,9,8,0,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step33099 : Forces 14 118 11 [1,3,0,9,8,0,0,0,0,6,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17602 : Forces 14 118 10 [1,3,0,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33094⟩, True.intro⟩, True.intro⟩, step33095⟩, step33096⟩, step33097⟩, step33098⟩, True.intro⟩, step33099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33100 : Forces 14 118 11 [1,3,0,0,8,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step63162 : Forces 14 118 12 [1,3,10,0,8,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step63163 : Forces 14 118 12 [1,3,10,11,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step109703 : Forces 14 118 13 [1,3,10,0,8,9,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step109704 : Forces 14 118 13 [1,3,10,12,8,9,11,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step177164 : Forces 14 118 16 [1,3,10,0,8,9,11,12,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177165 : Forces 14 118 16 [1,3,10,15,8,9,11,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step182976 : Forces 14 118 17 [1,3,10,0,8,9,11,12,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182977 : Forces 14 118 17 [1,3,10,16,8,9,11,12,15,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step182978 : Forces 14 118 17 [1,3,10,0,8,9,11,12,15,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177166 : Forces 14 118 16 [1,3,10,0,8,9,11,12,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step182976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177167 : Forces 14 118 16 [1,3,10,0,8,9,11,12,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167407 : Forces 14 118 15 [1,3,10,0,8,9,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177166⟩, True.intro⟩, step177167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148615 : Forces 14 118 14 [1,3,10,0,8,9,11,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167407
  decide +kernel

theorem step109705 : Forces 14 118 13 [1,3,10,0,8,9,11,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148615
  decide +kernel

theorem step177168 : Forces 14 118 16 [1,3,10,0,8,9,11,0,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177169 : Forces 14 118 16 [1,3,10,15,8,9,11,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182979 : Forces 14 118 17 [1,3,10,0,8,9,11,15,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182980 : Forces 14 118 17 [1,3,10,16,8,9,11,15,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step182981 : Forces 14 118 17 [1,3,10,0,8,9,11,15,12,6,16,5,2] [] Required := by
  refine collision 7 9 9 12 27 ?_
  decide +kernel

theorem step177170 : Forces 14 118 16 [1,3,10,0,8,9,11,15,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step182979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177171 : Forces 14 118 16 [1,3,10,0,8,9,11,0,12,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167408 : Forces 14 118 15 [1,3,10,0,8,9,11,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177170⟩, True.intro⟩, True.intro⟩, step177171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148616 : Forces 14 118 14 [1,3,10,0,8,9,11,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167408
  decide +kernel

theorem step109706 : Forces 14 118 13 [1,3,10,0,8,9,11,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148616
  decide +kernel

theorem step109707 : Forces 14 118 13 [1,3,10,0,8,9,11,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63164 : Forces 14 118 12 [1,3,10,0,8,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109705⟩, step109706⟩, True.intro⟩, step109707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109708 : Forces 14 118 13 [1,3,10,0,8,9,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step109709 : Forces 14 118 13 [1,3,10,12,8,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177172 : Forces 14 118 16 [1,3,10,0,8,9,12,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177173 : Forces 14 118 16 [1,3,10,15,8,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step177174 : Forces 14 118 16 [1,3,10,0,8,9,12,11,15,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step177175 : Forces 14 118 16 [1,3,10,0,8,9,12,11,0,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step167409 : Forces 14 118 15 [1,3,10,0,8,9,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177174⟩, True.intro⟩, step177175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148617 : Forces 14 118 14 [1,3,10,0,8,9,12,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167409
  decide +kernel

theorem step109710 : Forces 14 118 13 [1,3,10,0,8,9,12,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148617
  decide +kernel

theorem step177176 : Forces 14 118 16 [1,3,10,0,8,9,0,11,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177177 : Forces 14 118 16 [1,3,10,15,8,9,0,11,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182982 : Forces 14 118 17 [1,3,10,0,8,9,15,11,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182983 : Forces 14 118 17 [1,3,10,16,8,9,15,11,12,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182984 : Forces 14 118 17 [1,3,10,0,8,9,15,11,12,6,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step177178 : Forces 14 118 16 [1,3,10,0,8,9,15,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step182982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182985 : Forces 14 118 17 [1,3,10,0,8,9,0,11,12,6,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step182986 : Forces 14 118 17 [1,3,10,16,8,9,0,11,12,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step182987 : Forces 14 118 17 [1,3,10,0,8,9,16,11,12,6,15,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step177179 : Forces 14 118 16 [1,3,10,0,8,9,0,11,12,6,15,5,2] [] Required := by
  refine splitGap ?_ step182985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182986⟩, True.intro⟩, True.intro⟩, step182987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167410 : Forces 14 118 15 [1,3,10,0,8,9,0,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177177⟩, True.intro⟩, True.intro⟩, step177178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148618 : Forces 14 118 14 [1,3,10,0,8,9,0,11,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167410
  decide +kernel

theorem step109711 : Forces 14 118 13 [1,3,10,0,8,9,0,11,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148618
  decide +kernel

theorem step109712 : Forces 14 118 13 [1,3,10,0,8,9,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63165 : Forces 14 118 12 [1,3,10,0,8,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109709⟩, True.intro⟩, True.intro⟩, step109710⟩, True.intro⟩, step109711⟩, True.intro⟩, step109712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63166 : Forces 14 118 12 [1,3,10,0,8,9,0,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63167 : Forces 14 118 12 [1,3,10,0,8,9,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step33101 : Forces 14 118 11 [1,3,10,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63163⟩, True.intro⟩, True.intro⟩, step63164⟩, step63165⟩, step63166⟩, True.intro⟩, step63167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63168 : Forces 14 118 12 [1,3,0,10,8,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step63169 : Forces 14 118 12 [1,3,11,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step109713 : Forces 14 118 13 [1,3,0,10,8,9,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step109714 : Forces 14 118 13 [1,3,12,10,8,9,11,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step148619 : Forces 14 118 14 [1,3,0,10,8,9,11,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148620 : Forces 14 118 14 [1,3,13,10,8,9,11,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step148621 : Forces 14 118 14 [1,3,0,10,8,9,11,12,13,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step148622 : Forces 14 118 14 [1,3,0,10,8,9,11,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109715 : Forces 14 118 13 [1,3,0,10,8,9,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148621⟩, True.intro⟩, step148622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109716 : Forces 14 118 13 [1,3,0,10,8,9,11,0,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109717 : Forces 14 118 13 [1,3,0,10,8,9,11,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63170 : Forces 14 118 12 [1,3,0,10,8,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109715⟩, step109716⟩, True.intro⟩, step109717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109718 : Forces 14 118 13 [1,3,0,10,8,9,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109719 : Forces 14 118 13 [1,3,12,10,8,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148623 : Forces 14 118 14 [1,3,0,10,8,9,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148624 : Forces 14 118 14 [1,3,13,10,8,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step148625 : Forces 14 118 14 [1,3,0,10,8,9,12,11,13,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step148626 : Forces 14 118 14 [1,3,0,10,8,9,12,11,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step109720 : Forces 14 118 13 [1,3,0,10,8,9,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148625⟩, True.intro⟩, step148626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109721 : Forces 14 118 13 [1,3,0,10,8,9,0,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109722 : Forces 14 118 13 [1,3,0,10,8,9,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63171 : Forces 14 118 12 [1,3,0,10,8,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109720⟩, True.intro⟩, step109721⟩, True.intro⟩, step109722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63172 : Forces 14 118 12 [1,3,0,10,8,9,0,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63173 : Forces 14 118 12 [1,3,0,10,8,9,0,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step33102 : Forces 14 118 11 [1,3,0,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63170⟩, step63171⟩, step63172⟩, True.intro⟩, step63173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63174 : Forces 14 118 12 [1,3,0,0,8,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step109723 : Forces 14 118 13 [1,3,11,0,8,9,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step109724 : Forces 14 118 13 [1,3,11,12,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148627 : Forces 14 118 14 [1,3,11,0,8,9,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148628 : Forces 14 118 14 [1,3,11,13,8,9,10,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step148629 : Forces 14 118 14 [1,3,11,0,8,9,10,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148630 : Forces 14 118 14 [1,3,11,0,8,9,10,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step109725 : Forces 14 118 13 [1,3,11,0,8,9,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148629⟩, True.intro⟩, step148630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148631 : Forces 14 118 14 [1,3,11,0,8,9,10,0,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148632 : Forces 14 118 14 [1,3,11,13,8,9,10,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step182988 : Forces 14 118 17 [1,3,11,0,8,9,10,13,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182989 : Forces 14 118 17 [1,3,11,16,8,9,10,13,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step182990 : Forces 14 118 17 [1,3,11,0,8,9,10,13,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177180 : Forces 14 118 16 [1,3,11,0,8,9,10,13,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step182988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167411 : Forces 14 118 15 [1,3,11,0,8,9,10,13,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177180
  decide +kernel

theorem step148633 : Forces 14 118 14 [1,3,11,0,8,9,10,13,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167411
  decide +kernel

theorem step148634 : Forces 14 118 14 [1,3,11,0,8,9,10,0,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109726 : Forces 14 118 13 [1,3,11,0,8,9,10,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148633⟩, True.intro⟩, True.intro⟩, step148634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109727 : Forces 14 118 13 [1,3,11,0,8,9,10,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63175 : Forces 14 118 12 [1,3,11,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109725⟩, step109726⟩, True.intro⟩, step109727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63176 : Forces 14 118 12 [1,3,0,11,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step109728 : Forces 14 118 13 [1,3,0,0,8,9,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148635 : Forces 14 118 14 [1,3,12,0,8,9,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148636 : Forces 14 118 14 [1,3,12,13,8,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148637 : Forces 14 118 14 [1,3,12,0,8,9,10,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148638 : Forces 14 118 14 [1,3,12,0,8,9,10,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step109729 : Forces 14 118 13 [1,3,12,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148637⟩, True.intro⟩, step148638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148639 : Forces 14 118 14 [1,3,0,12,8,9,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148640 : Forces 14 118 14 [1,3,13,12,8,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step148641 : Forces 14 118 14 [1,3,0,12,8,9,10,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148642 : Forces 14 118 14 [1,3,0,12,8,9,10,11,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step109730 : Forces 14 118 13 [1,3,0,12,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148641⟩, True.intro⟩, step148642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148643 : Forces 14 118 14 [1,3,0,0,8,9,10,11,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step148644 : Forces 14 118 14 [1,3,13,0,8,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step148645 : Forces 14 118 14 [1,3,0,13,8,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148646 : Forces 14 118 14 [1,3,0,0,8,9,10,11,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109731 : Forces 14 118 13 [1,3,0,0,8,9,10,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148644⟩, step148645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109732 : Forces 14 118 13 [1,3,0,0,8,9,10,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63177 : Forces 14 118 12 [1,3,0,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109729⟩, step109730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109731⟩, True.intro⟩, step109732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63178 : Forces 14 118 12 [1,3,0,0,8,9,10,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63179 : Forces 14 118 12 [1,3,0,0,8,9,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step33103 : Forces 14 118 11 [1,3,0,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63175⟩, step63176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63177⟩, step63178⟩, True.intro⟩, step63179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63180 : Forces 14 118 12 [1,3,0,0,8,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step109733 : Forces 14 118 13 [1,3,11,0,8,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step109734 : Forces 14 118 13 [1,3,11,12,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148647 : Forces 14 118 14 [1,3,11,0,8,9,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148648 : Forces 14 118 14 [1,3,11,13,8,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148649 : Forces 14 118 14 [1,3,11,0,8,9,12,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148650 : Forces 14 118 14 [1,3,11,0,8,9,12,10,0,6,13,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x54a4a058841842082102),(1428,p 0x152528122106)] ?_
  decide +kernel

theorem step109735 : Forces 14 118 13 [1,3,11,0,8,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148649⟩, True.intro⟩, step148650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148651 : Forces 14 118 14 [1,3,11,0,8,9,0,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148652 : Forces 14 118 14 [1,3,11,13,8,9,0,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step148653 : Forces 14 118 14 [1,3,11,0,8,9,13,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step148654 : Forces 14 118 14 [1,3,11,0,8,9,0,10,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109736 : Forces 14 118 13 [1,3,11,0,8,9,0,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148652⟩, True.intro⟩, True.intro⟩, step148653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109737 : Forces 14 118 13 [1,3,11,0,8,9,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63181 : Forces 14 118 12 [1,3,11,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109734⟩, True.intro⟩, True.intro⟩, step109735⟩, True.intro⟩, step109736⟩, True.intro⟩, step109737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109738 : Forces 14 118 13 [1,3,0,11,8,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109739 : Forces 14 118 13 [1,3,12,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148655 : Forces 14 118 14 [1,3,0,11,8,9,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148656 : Forces 14 118 14 [1,3,13,11,8,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step148657 : Forces 14 118 14 [1,3,0,11,8,9,12,10,13,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step148658 : Forces 14 118 14 [1,3,0,11,8,9,12,10,0,6,13,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step109740 : Forces 14 118 13 [1,3,0,11,8,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148657⟩, True.intro⟩, step148658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109741 : Forces 14 118 13 [1,3,0,11,8,9,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step109742 : Forces 14 118 13 [1,3,0,11,8,9,0,10,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63182 : Forces 14 118 12 [1,3,0,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109740⟩, True.intro⟩, step109741⟩, True.intro⟩, step109742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109743 : Forces 14 118 13 [1,3,0,0,8,9,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148659 : Forces 14 118 14 [1,3,12,0,8,9,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148660 : Forces 14 118 14 [1,3,12,13,8,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step167412 : Forces 14 118 15 [1,3,12,0,8,9,11,10,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167413 : Forces 14 118 15 [1,3,12,14,8,9,11,10,13,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step167414 : Forces 14 118 15 [1,3,12,0,8,9,11,10,13,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step148661 : Forces 14 118 14 [1,3,12,0,8,9,11,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148662 : Forces 14 118 14 [1,3,12,0,8,9,11,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109744 : Forces 14 118 13 [1,3,12,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148661⟩, True.intro⟩, step148662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109745 : Forces 14 118 13 [1,3,0,12,8,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step109746 : Forces 14 118 13 [1,3,0,0,8,9,11,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step109747 : Forces 14 118 13 [1,3,0,0,8,9,11,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63183 : Forces 14 118 12 [1,3,0,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109744⟩, step109745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109746⟩, True.intro⟩, step109747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63184 : Forces 14 118 12 [1,3,0,0,8,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63185 : Forces 14 118 12 [1,3,0,0,8,9,0,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step33104 : Forces 14 118 11 [1,3,0,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63181⟩, step63182⟩, True.intro⟩, True.intro⟩, step63183⟩, True.intro⟩, step63184⟩, True.intro⟩, step63185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63186 : Forces 14 118 12 [1,3,0,0,8,9,0,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step109748 : Forces 14 118 13 [1,3,11,0,8,9,0,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step109749 : Forces 14 118 13 [1,3,11,12,8,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step148663 : Forces 14 118 14 [1,3,11,0,8,9,12,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148664 : Forces 14 118 14 [1,3,11,13,8,9,12,0,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148665 : Forces 14 118 14 [1,3,11,0,8,9,12,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148666 : Forces 14 118 14 [1,3,11,0,8,9,12,0,10,6,13,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step109750 : Forces 14 118 13 [1,3,11,0,8,9,12,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148665⟩, True.intro⟩, True.intro⟩, step148666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148667 : Forces 14 118 14 [1,3,11,0,8,9,0,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148668 : Forces 14 118 14 [1,3,11,13,8,9,0,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step148669 : Forces 14 118 14 [1,3,11,0,8,9,13,12,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step148670 : Forces 14 118 14 [1,3,11,0,8,9,0,12,10,6,13,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step109751 : Forces 14 118 13 [1,3,11,0,8,9,0,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148668⟩, True.intro⟩, True.intro⟩, step148669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109752 : Forces 14 118 13 [1,3,11,0,8,9,0,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63187 : Forces 14 118 12 [1,3,11,0,8,9,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109749⟩, True.intro⟩, True.intro⟩, step109750⟩, step109751⟩, True.intro⟩, True.intro⟩, step109752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63188 : Forces 14 118 12 [1,3,0,11,8,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109753 : Forces 14 118 13 [1,3,0,0,8,9,11,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step109754 : Forces 14 118 13 [1,3,12,0,8,9,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109755 : Forces 14 118 13 [1,3,0,12,8,9,11,0,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step109756 : Forces 14 118 13 [1,3,0,0,8,9,11,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step109757 : Forces 14 118 13 [1,3,0,0,8,9,11,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63189 : Forces 14 118 12 [1,3,0,0,8,9,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109754⟩, step109755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109756⟩, True.intro⟩, True.intro⟩, step109757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109758 : Forces 14 118 13 [1,3,0,0,8,9,0,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step109759 : Forces 14 118 13 [1,3,12,0,8,9,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109760 : Forces 14 118 13 [1,3,0,12,8,9,0,11,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109761 : Forces 14 118 13 [1,3,0,0,8,9,12,11,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109762 : Forces 14 118 13 [1,3,0,0,8,9,0,11,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63190 : Forces 14 118 12 [1,3,0,0,8,9,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109759⟩, step109760⟩, True.intro⟩, True.intro⟩, step109761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63191 : Forces 14 118 12 [1,3,0,0,8,9,0,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33105 : Forces 14 118 11 [1,3,0,0,8,9,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63187⟩, step63188⟩, True.intro⟩, True.intro⟩, step63189⟩, step63190⟩, True.intro⟩, True.intro⟩, step63191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33106 : Forces 14 118 11 [1,3,0,0,8,9,0,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17603 : Forces 14 118 10 [1,3,0,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33101⟩, step33102⟩, True.intro⟩, True.intro⟩, step33103⟩, step33104⟩, step33105⟩, True.intro⟩, step33106⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
