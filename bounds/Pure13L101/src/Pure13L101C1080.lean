import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step74435 : Forces 13 101 10 [1,4,0,3,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74436 : Forces 13 101 10 [1,4,9,3,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step134190 : Forces 13 101 11 [1,4,0,3,9,7,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step134191 : Forces 13 101 11 [1,4,10,3,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step210245 : Forces 13 101 12 [1,4,0,3,9,7,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step210246 : Forces 13 101 12 [1,4,11,3,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step376690 : Forces 13 101 14 [1,4,0,3,9,7,10,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step376691 : Forces 13 101 14 [1,4,13,3,9,7,10,11,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step376692 : Forces 13 101 14 [1,4,0,3,9,7,10,11,13,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x64c5245a9034618830c2)] ?_
  decide +kernel

theorem step376693 : Forces 13 101 14 [1,4,0,3,9,7,10,11,0,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step302644 : Forces 13 101 13 [1,4,0,3,9,7,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step376690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376692⟩, step376693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210247 : Forces 13 101 12 [1,4,0,3,9,7,10,11,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302644
  decide +kernel

theorem step376694 : Forces 13 101 14 [1,4,0,3,9,7,10,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376695 : Forces 13 101 14 [1,4,13,3,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step418015 : Forces 13 101 15 [1,4,0,3,9,7,10,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418016 : Forces 13 101 15 [1,4,14,3,9,7,10,13,11,0,6,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step438457 : Forces 13 101 16 [1,4,0,3,9,7,10,13,11,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step438458 : Forces 13 101 16 [1,4,15,3,9,7,10,13,11,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step418017 : Forces 13 101 15 [1,4,0,3,9,7,10,13,11,14,6,2] [] Required := by
  refine splitGap ?_ step438457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376696 : Forces 13 101 14 [1,4,0,3,9,7,10,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step418015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376697 : Forces 13 101 14 [1,4,0,3,9,7,10,0,11,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step302645 : Forces 13 101 13 [1,4,0,3,9,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step376694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376696⟩, True.intro⟩, step376697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210248 : Forces 13 101 12 [1,4,0,3,9,7,10,0,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302645
  decide +kernel

theorem step210249 : Forces 13 101 12 [1,4,0,3,9,7,10,0,0,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step134192 : Forces 13 101 11 [1,4,0,3,9,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step210245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210247⟩, step210248⟩, step210249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210250 : Forces 13 101 12 [1,4,0,3,9,7,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step210251 : Forces 13 101 12 [1,4,11,3,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step210252 : Forces 13 101 12 [1,4,0,3,9,7,11,10,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98940949c4a4c34618830c2),(1667,p 0x2a4a52),(833,p 0x5294)] ?_
  decide +kernel

theorem step210253 : Forces 13 101 12 [1,4,0,3,9,7,0,10,11,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839441c834618830c2),(1667,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step210254 : Forces 13 101 12 [1,4,0,3,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step134193 : Forces 13 101 11 [1,4,0,3,9,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step210250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210252⟩, True.intro⟩, step210253⟩, step210254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210255 : Forces 13 101 12 [1,4,0,3,9,7,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210256 : Forces 13 101 12 [1,4,11,3,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step376698 : Forces 13 101 14 [1,4,0,3,9,7,11,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376699 : Forces 13 101 14 [1,4,13,3,9,7,11,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step418018 : Forces 13 101 15 [1,4,0,3,9,7,11,13,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418019 : Forces 13 101 15 [1,4,14,3,9,7,11,13,10,0,6,2] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step418020 : Forces 13 101 15 [1,4,0,3,9,7,11,13,10,14,6,2] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step376700 : Forces 13 101 14 [1,4,0,3,9,7,11,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step418018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376701 : Forces 13 101 14 [1,4,0,3,9,7,11,0,10,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step302646 : Forces 13 101 13 [1,4,0,3,9,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step376698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376700⟩, True.intro⟩, step376701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210257 : Forces 13 101 12 [1,4,0,3,9,7,11,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302646
  decide +kernel

theorem step376702 : Forces 13 101 14 [1,4,0,3,9,7,0,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step376703 : Forces 13 101 14 [1,4,13,3,9,7,0,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step376704 : Forces 13 101 14 [1,4,0,3,9,7,13,11,10,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x64c524629034618830c2)] ?_
  decide +kernel

theorem step376705 : Forces 13 101 14 [1,4,0,3,9,7,0,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step302647 : Forces 13 101 13 [1,4,0,3,9,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step376702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376704⟩, True.intro⟩, True.intro⟩, step376705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210258 : Forces 13 101 12 [1,4,0,3,9,7,0,11,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302647
  decide +kernel

theorem step210259 : Forces 13 101 12 [1,4,0,3,9,7,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step134194 : Forces 13 101 11 [1,4,0,3,9,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step210255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210257⟩, step210258⟩, True.intro⟩, step210259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134195 : Forces 13 101 11 [1,4,0,3,9,7,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step74437 : Forces 13 101 10 [1,4,0,3,9,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step134190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134192⟩, step134193⟩, step134194⟩, step134195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134196 : Forces 13 101 11 [1,4,0,3,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134197 : Forces 13 101 11 [1,4,10,3,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step210260 : Forces 13 101 12 [1,4,0,3,10,7,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step210261 : Forces 13 101 12 [1,4,11,3,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step210262 : Forces 13 101 12 [1,4,0,3,10,7,9,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step302648 : Forces 13 101 13 [1,4,0,3,10,7,9,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302649 : Forces 13 101 13 [1,4,12,3,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step418021 : Forces 13 101 15 [1,4,0,3,10,7,9,12,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418022 : Forces 13 101 15 [1,4,14,3,10,7,9,12,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step418023 : Forces 13 101 15 [1,4,0,3,10,7,9,12,11,14,6,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step376706 : Forces 13 101 14 [1,4,0,3,10,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step418021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302650 : Forces 13 101 13 [1,4,0,3,10,7,9,12,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376706
  decide +kernel

theorem step302651 : Forces 13 101 13 [1,4,0,3,10,7,9,0,11,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step210263 : Forces 13 101 12 [1,4,0,3,10,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step302648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302650⟩, True.intro⟩, step302651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210264 : Forces 13 101 12 [1,4,0,3,10,7,9,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step134198 : Forces 13 101 11 [1,4,0,3,10,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step210260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210262⟩, step210263⟩, step210264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210265 : Forces 13 101 12 [1,4,0,3,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210266 : Forces 13 101 12 [1,4,11,3,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step302652 : Forces 13 101 13 [1,4,0,3,11,7,9,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302653 : Forces 13 101 13 [1,4,12,3,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step376707 : Forces 13 101 14 [1,4,0,3,11,7,9,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376708 : Forces 13 101 14 [1,4,13,3,11,7,9,10,12,0,6,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step376709 : Forces 13 101 14 [1,4,0,3,11,7,9,10,12,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step302654 : Forces 13 101 13 [1,4,0,3,11,7,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step376707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302655 : Forces 13 101 13 [1,4,0,3,11,7,9,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step210267 : Forces 13 101 12 [1,4,0,3,11,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step302652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302654⟩, step302655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302656 : Forces 13 101 13 [1,4,0,3,0,7,9,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302657 : Forces 13 101 13 [1,4,12,3,0,7,9,10,11,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step302658 : Forces 13 101 13 [1,4,0,3,12,7,9,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step376710 : Forces 13 101 14 [1,4,0,3,0,7,9,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376711 : Forces 13 101 14 [1,4,13,3,0,7,9,10,11,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376712 : Forces 13 101 14 [1,4,0,3,13,7,9,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step302659 : Forces 13 101 13 [1,4,0,3,0,7,9,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step376710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376711⟩, True.intro⟩, step376712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210268 : Forces 13 101 12 [1,4,0,3,0,7,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step302656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302657⟩, True.intro⟩, step302658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210269 : Forces 13 101 12 [1,4,0,3,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step134199 : Forces 13 101 11 [1,4,0,3,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step210265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210266⟩, True.intro⟩, step210267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210268⟩, step210269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210270 : Forces 13 101 12 [1,4,0,3,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210271 : Forces 13 101 12 [1,4,11,3,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302660 : Forces 13 101 13 [1,4,0,3,11,7,9,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302661 : Forces 13 101 13 [1,4,12,3,11,7,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step302662 : Forces 13 101 13 [1,4,0,3,11,7,9,12,10,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step302663 : Forces 13 101 13 [1,4,0,3,11,7,9,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step210272 : Forces 13 101 12 [1,4,0,3,11,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step302660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302662⟩, True.intro⟩, step302663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302664 : Forces 13 101 13 [1,4,0,3,0,7,9,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302665 : Forces 13 101 13 [1,4,12,3,0,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step376713 : Forces 13 101 14 [1,4,0,3,12,7,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376714 : Forces 13 101 14 [1,4,13,3,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step376715 : Forces 13 101 14 [1,4,0,3,12,7,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step302666 : Forces 13 101 13 [1,4,0,3,12,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step376713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302667 : Forces 13 101 13 [1,4,0,3,0,7,9,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210273 : Forces 13 101 12 [1,4,0,3,0,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step302664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302665⟩, True.intro⟩, step302666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302668 : Forces 13 101 13 [1,4,0,3,0,7,9,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302669 : Forces 13 101 13 [1,4,12,3,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302670 : Forces 13 101 13 [1,4,0,3,12,7,9,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step302671 : Forces 13 101 13 [1,4,0,3,0,7,9,12,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step210274 : Forces 13 101 12 [1,4,0,3,0,7,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step302668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302669⟩, True.intro⟩, step302670⟩, True.intro⟩, True.intro⟩, step302671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134200 : Forces 13 101 11 [1,4,0,3,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step210270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210271⟩, True.intro⟩, step210272⟩, True.intro⟩, True.intro⟩, step210273⟩, True.intro⟩, step210274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134201 : Forces 13 101 11 [1,4,0,3,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step74438 : Forces 13 101 10 [1,4,0,3,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step134196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134197⟩, True.intro⟩, step134198⟩, True.intro⟩, True.intro⟩, step134199⟩, step134200⟩, step134201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134202 : Forces 13 101 11 [1,4,0,3,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134203 : Forces 13 101 11 [1,4,10,3,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step210275 : Forces 13 101 12 [1,4,0,3,10,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step210276 : Forces 13 101 12 [1,4,11,3,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step210277 : Forces 13 101 12 [1,4,0,3,10,7,11,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step210278 : Forces 13 101 12 [1,4,0,3,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step210279 : Forces 13 101 12 [1,4,0,3,10,7,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step134204 : Forces 13 101 11 [1,4,0,3,10,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step210275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210277⟩, True.intro⟩, step210278⟩, step210279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210280 : Forces 13 101 12 [1,4,0,3,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210281 : Forces 13 101 12 [1,4,11,3,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step302672 : Forces 13 101 13 [1,4,0,3,11,7,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302673 : Forces 13 101 13 [1,4,12,3,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step302674 : Forces 13 101 13 [1,4,0,3,11,7,10,9,12,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step302675 : Forces 13 101 13 [1,4,0,3,11,7,10,9,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step210282 : Forces 13 101 12 [1,4,0,3,11,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step302672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302674⟩, step302675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302676 : Forces 13 101 13 [1,4,0,3,0,7,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302677 : Forces 13 101 13 [1,4,12,3,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step302678 : Forces 13 101 13 [1,4,0,3,12,7,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step302679 : Forces 13 101 13 [1,4,0,3,0,7,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210283 : Forces 13 101 12 [1,4,0,3,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step302676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302677⟩, True.intro⟩, step302678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210284 : Forces 13 101 12 [1,4,0,3,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step134205 : Forces 13 101 11 [1,4,0,3,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step210280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210281⟩, True.intro⟩, step210282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210283⟩, step210284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210285 : Forces 13 101 12 [1,4,0,3,0,7,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210286 : Forces 13 101 12 [1,4,11,3,0,7,0,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step302680 : Forces 13 101 13 [1,4,0,3,11,7,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302681 : Forces 13 101 13 [1,4,12,3,11,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302682 : Forces 13 101 13 [1,4,0,3,11,7,12,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step302683 : Forces 13 101 13 [1,4,0,3,11,7,0,9,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step210287 : Forces 13 101 12 [1,4,0,3,11,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step302680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302682⟩, True.intro⟩, True.intro⟩, step302683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302684 : Forces 13 101 13 [1,4,0,3,0,7,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302685 : Forces 13 101 13 [1,4,12,3,0,7,11,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302686 : Forces 13 101 13 [1,4,0,3,12,7,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step302687 : Forces 13 101 13 [1,4,0,3,0,7,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210288 : Forces 13 101 12 [1,4,0,3,0,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step302684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302685⟩, True.intro⟩, step302686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210289 : Forces 13 101 12 [1,4,0,3,0,7,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134206 : Forces 13 101 11 [1,4,0,3,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step210285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210286⟩, True.intro⟩, step210287⟩, True.intro⟩, step210288⟩, True.intro⟩, True.intro⟩, step210289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210290 : Forces 13 101 12 [1,4,0,3,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210291 : Forces 13 101 12 [1,4,11,3,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step210292 : Forces 13 101 12 [1,4,0,3,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step210293 : Forces 13 101 12 [1,4,0,3,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step302688 : Forces 13 101 13 [1,4,0,3,0,7,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302689 : Forces 13 101 13 [1,4,12,3,0,7,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step376716 : Forces 13 101 14 [1,4,0,3,12,7,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376717 : Forces 13 101 14 [1,4,13,3,12,7,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376718 : Forces 13 101 14 [1,4,0,3,12,7,13,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step302690 : Forces 13 101 13 [1,4,0,3,12,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step376716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302691 : Forces 13 101 13 [1,4,0,3,0,7,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step210294 : Forces 13 101 12 [1,4,0,3,0,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step302688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302689⟩, True.intro⟩, step302690⟩, True.intro⟩, step302691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134207 : Forces 13 101 11 [1,4,0,3,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step210290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210291⟩, True.intro⟩, step210292⟩, True.intro⟩, step210293⟩, True.intro⟩, step210294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74439 : Forces 13 101 10 [1,4,0,3,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step134202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134203⟩, True.intro⟩, step134204⟩, True.intro⟩, step134205⟩, True.intro⟩, step134206⟩, step134207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134208 : Forces 13 101 11 [1,4,0,3,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134209 : Forces 13 101 11 [1,4,10,3,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step210295 : Forces 13 101 12 [1,4,0,3,10,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210296 : Forces 13 101 12 [1,4,11,3,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step302692 : Forces 13 101 13 [1,4,0,3,10,7,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302693 : Forces 13 101 13 [1,4,12,3,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step418024 : Forces 13 101 15 [1,4,0,3,10,7,11,12,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418025 : Forces 13 101 15 [1,4,14,3,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step418026 : Forces 13 101 15 [1,4,0,3,10,7,11,12,9,14,6,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step376719 : Forces 13 101 14 [1,4,0,3,10,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step418024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302694 : Forces 13 101 13 [1,4,0,3,10,7,11,12,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376719
  decide +kernel

theorem step302695 : Forces 13 101 13 [1,4,0,3,10,7,11,0,9,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step210297 : Forces 13 101 12 [1,4,0,3,10,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step302692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302694⟩, True.intro⟩, step302695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210298 : Forces 13 101 12 [1,4,0,3,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step210299 : Forces 13 101 12 [1,4,0,3,10,7,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step134210 : Forces 13 101 11 [1,4,0,3,10,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step210295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210297⟩, step210298⟩, True.intro⟩, step210299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210300 : Forces 13 101 12 [1,4,0,3,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210301 : Forces 13 101 12 [1,4,11,3,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x192949264a0e21061e3148),(1,p 0xc94a49321071a2948)] ?_
  decide +kernel

theorem step302696 : Forces 13 101 13 [1,4,0,3,11,7,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302697 : Forces 13 101 13 [1,4,12,3,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step302698 : Forces 13 101 13 [1,4,0,3,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step302699 : Forces 13 101 13 [1,4,0,3,11,7,10,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step210302 : Forces 13 101 12 [1,4,0,3,11,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step302696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302698⟩, True.intro⟩, step302699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302700 : Forces 13 101 13 [1,4,0,3,0,7,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302701 : Forces 13 101 13 [1,4,12,3,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step376720 : Forces 13 101 14 [1,4,0,3,12,7,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376721 : Forces 13 101 14 [1,4,13,3,12,7,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step376722 : Forces 13 101 14 [1,4,0,3,12,7,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step302702 : Forces 13 101 13 [1,4,0,3,12,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step376720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302703 : Forces 13 101 13 [1,4,0,3,0,7,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step210303 : Forces 13 101 12 [1,4,0,3,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step302700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302701⟩, True.intro⟩, step302702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210304 : Forces 13 101 12 [1,4,0,3,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step134211 : Forces 13 101 11 [1,4,0,3,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step210300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210301⟩, True.intro⟩, step210302⟩, True.intro⟩, True.intro⟩, step210303⟩, True.intro⟩, step210304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210305 : Forces 13 101 12 [1,4,0,3,0,7,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210306 : Forces 13 101 12 [1,4,11,3,0,7,0,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step302704 : Forces 13 101 13 [1,4,0,3,11,7,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302705 : Forces 13 101 13 [1,4,12,3,11,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302706 : Forces 13 101 13 [1,4,0,3,11,7,12,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step302707 : Forces 13 101 13 [1,4,0,3,11,7,0,10,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step210307 : Forces 13 101 12 [1,4,0,3,11,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step302704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302706⟩, True.intro⟩, True.intro⟩, step302707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302708 : Forces 13 101 13 [1,4,0,3,0,7,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302709 : Forces 13 101 13 [1,4,12,3,0,7,11,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step302710 : Forces 13 101 13 [1,4,0,3,12,7,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step302711 : Forces 13 101 13 [1,4,0,3,0,7,11,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step210308 : Forces 13 101 12 [1,4,0,3,0,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step302708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302709⟩, True.intro⟩, step302710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210309 : Forces 13 101 12 [1,4,0,3,0,7,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step134212 : Forces 13 101 11 [1,4,0,3,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step210305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210306⟩, True.intro⟩, step210307⟩, True.intro⟩, step210308⟩, True.intro⟩, True.intro⟩, step210309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210310 : Forces 13 101 12 [1,4,0,3,0,7,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210311 : Forces 13 101 12 [1,4,11,3,0,7,0,0,9,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step210312 : Forces 13 101 12 [1,4,0,3,11,7,0,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step210313 : Forces 13 101 12 [1,4,0,3,0,7,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step302712 : Forces 13 101 13 [1,4,0,3,0,7,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302713 : Forces 13 101 13 [1,4,12,3,0,7,0,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step302714 : Forces 13 101 13 [1,4,0,3,12,7,0,11,9,10,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step302715 : Forces 13 101 13 [1,4,0,3,0,7,12,11,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210314 : Forces 13 101 12 [1,4,0,3,0,7,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step302712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302713⟩, True.intro⟩, step302714⟩, True.intro⟩, step302715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134213 : Forces 13 101 11 [1,4,0,3,0,7,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step210310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210311⟩, True.intro⟩, step210312⟩, True.intro⟩, step210313⟩, step210314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74440 : Forces 13 101 10 [1,4,0,3,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step134208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134209⟩, True.intro⟩, step134210⟩, True.intro⟩, step134211⟩, step134212⟩, True.intro⟩, step134213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134214 : Forces 13 101 11 [1,4,0,3,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134215 : Forces 13 101 11 [1,4,10,3,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step134216 : Forces 13 101 11 [1,4,0,3,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step134217 : Forces 13 101 11 [1,4,0,3,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step210315 : Forces 13 101 12 [1,4,0,3,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210316 : Forces 13 101 12 [1,4,11,3,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302716 : Forces 13 101 13 [1,4,0,3,11,7,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302717 : Forces 13 101 13 [1,4,12,3,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376723 : Forces 13 101 14 [1,4,0,3,11,7,12,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376724 : Forces 13 101 14 [1,4,13,3,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376725 : Forces 13 101 14 [1,4,0,3,11,7,12,10,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step302718 : Forces 13 101 13 [1,4,0,3,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step376723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302719 : Forces 13 101 13 [1,4,0,3,11,7,0,10,12,9,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step210317 : Forces 13 101 12 [1,4,0,3,11,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step302716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302718⟩, True.intro⟩, step302719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302720 : Forces 13 101 13 [1,4,0,3,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302721 : Forces 13 101 13 [1,4,12,3,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302722 : Forces 13 101 13 [1,4,0,3,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302723 : Forces 13 101 13 [1,4,0,3,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step210318 : Forces 13 101 12 [1,4,0,3,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step302720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302721⟩, True.intro⟩, step302722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302724 : Forces 13 101 13 [1,4,0,3,0,7,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302725 : Forces 13 101 13 [1,4,12,3,0,7,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302726 : Forces 13 101 13 [1,4,0,3,12,7,0,10,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step376726 : Forces 13 101 14 [1,4,0,3,0,7,12,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376727 : Forces 13 101 14 [1,4,13,3,0,7,12,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376728 : Forces 13 101 14 [1,4,0,3,13,7,12,10,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step302727 : Forces 13 101 13 [1,4,0,3,0,7,12,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step376726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376727⟩, True.intro⟩, step376728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210319 : Forces 13 101 12 [1,4,0,3,0,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step302724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302725⟩, True.intro⟩, step302726⟩, True.intro⟩, step302727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134218 : Forces 13 101 11 [1,4,0,3,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step210315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210316⟩, True.intro⟩, step210317⟩, True.intro⟩, step210318⟩, True.intro⟩, step210319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210320 : Forces 13 101 12 [1,4,0,3,0,7,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210321 : Forces 13 101 12 [1,4,11,3,0,7,0,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302728 : Forces 13 101 13 [1,4,0,3,11,7,0,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step302729 : Forces 13 101 13 [1,4,12,3,11,7,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302730 : Forces 13 101 13 [1,4,0,3,11,7,12,0,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step376729 : Forces 13 101 14 [1,4,0,3,11,7,0,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376730 : Forces 13 101 14 [1,4,13,3,11,7,0,12,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376731 : Forces 13 101 14 [1,4,0,3,11,7,13,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step302731 : Forces 13 101 13 [1,4,0,3,11,7,0,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step376729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210322 : Forces 13 101 12 [1,4,0,3,11,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step302728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302730⟩, step302731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302732 : Forces 13 101 13 [1,4,0,3,0,7,11,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302733 : Forces 13 101 13 [1,4,12,3,0,7,11,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302734 : Forces 13 101 13 [1,4,0,3,12,7,11,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step376732 : Forces 13 101 14 [1,4,0,3,0,7,11,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376733 : Forces 13 101 14 [1,4,13,3,0,7,11,12,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376734 : Forces 13 101 14 [1,4,0,3,13,7,11,12,10,9,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step302735 : Forces 13 101 13 [1,4,0,3,0,7,11,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step376732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376733⟩, True.intro⟩, step376734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210323 : Forces 13 101 12 [1,4,0,3,0,7,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step302732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302733⟩, True.intro⟩, step302734⟩, True.intro⟩, True.intro⟩, step302735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302736 : Forces 13 101 13 [1,4,0,3,0,7,0,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302737 : Forces 13 101 13 [1,4,12,3,0,7,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302738 : Forces 13 101 13 [1,4,0,3,12,7,0,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302739 : Forces 13 101 13 [1,4,0,3,0,7,12,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210324 : Forces 13 101 12 [1,4,0,3,0,7,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step302736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302737⟩, True.intro⟩, step302738⟩, True.intro⟩, step302739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134219 : Forces 13 101 11 [1,4,0,3,0,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step210320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210321⟩, True.intro⟩, step210322⟩, True.intro⟩, step210323⟩, step210324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74441 : Forces 13 101 10 [1,4,0,3,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step134214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134215⟩, True.intro⟩, step134216⟩, True.intro⟩, step134217⟩, step134218⟩, step134219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34879 : Forces 13 101 9 [1,4,0,3,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step74435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74436⟩, True.intro⟩, step74437⟩, True.intro⟩, step74438⟩, step74439⟩, step74440⟩, step74441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15511 : Forces 13 101 8 [1,4,0,3,0,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34879
  decide +kernel

end Pure13L101
