import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33557 : Forces 14 118 11 [1,4,0,3,0,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step33558 : Forces 14 118 11 [1,4,10,3,0,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33559 : Forces 14 118 11 [1,4,0,3,10,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33560 : Forces 14 118 11 [1,4,0,3,0,9,10,0,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step64206 : Forces 14 118 12 [1,4,0,3,0,9,0,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64207 : Forces 14 118 12 [1,4,11,3,0,9,0,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64208 : Forces 14 118 12 [1,4,0,3,11,9,0,10,0,0,7,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step111160 : Forces 14 118 13 [1,4,0,3,0,9,11,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111161 : Forces 14 118 13 [1,4,12,3,0,9,11,10,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111162 : Forces 14 118 13 [1,4,0,3,12,9,11,10,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167716 : Forces 14 118 15 [1,4,0,3,0,9,11,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167717 : Forces 14 118 15 [1,4,14,3,0,9,11,10,12,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step183121 : Forces 14 118 17 [1,4,0,3,14,9,11,10,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183122 : Forces 14 118 17 [1,4,16,3,14,9,11,10,12,0,7,6,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step183123 : Forces 14 118 17 [1,4,0,3,14,9,11,10,12,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step177444 : Forces 14 118 16 [1,4,0,3,14,9,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step183121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167718 : Forces 14 118 15 [1,4,0,3,14,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177444
  decide +kernel

theorem step167719 : Forces 14 118 15 [1,4,0,3,0,9,11,10,12,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step149679 : Forces 14 118 14 [1,4,0,3,0,9,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step167716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167717⟩, True.intro⟩, step167718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111163 : Forces 14 118 13 [1,4,0,3,0,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149679
  decide +kernel

theorem step111164 : Forces 14 118 13 [1,4,0,3,0,9,11,10,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step64209 : Forces 14 118 12 [1,4,0,3,0,9,11,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step111160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111161⟩, True.intro⟩, step111162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111163⟩, step111164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111165 : Forces 14 118 13 [1,4,0,3,0,9,0,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111166 : Forces 14 118 13 [1,4,12,3,0,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111167 : Forces 14 118 13 [1,4,0,3,12,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111168 : Forces 14 118 13 [1,4,0,3,0,9,12,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111169 : Forces 14 118 13 [1,4,0,3,0,9,0,10,11,12,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step64210 : Forces 14 118 12 [1,4,0,3,0,9,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step111165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111166⟩, True.intro⟩, step111167⟩, True.intro⟩, step111168⟩, True.intro⟩, True.intro⟩, step111169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64211 : Forces 14 118 12 [1,4,0,3,0,9,0,10,0,11,7,6,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33561 : Forces 14 118 11 [1,4,0,3,0,9,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step64206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64207⟩, True.intro⟩, step64208⟩, True.intro⟩, step64209⟩, True.intro⟩, step64210⟩, step64211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64212 : Forces 14 118 12 [1,4,0,3,0,9,0,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64213 : Forces 14 118 12 [1,4,11,3,0,9,0,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64214 : Forces 14 118 12 [1,4,0,3,11,9,0,0,10,0,7,6,2] [] Required := by
  refine priced 10005 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(624,p 0x2239ce)] ?_
  decide +kernel

theorem step111170 : Forces 14 118 13 [1,4,0,3,0,9,11,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111171 : Forces 14 118 13 [1,4,12,3,0,9,11,0,10,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111172 : Forces 14 118 13 [1,4,0,3,12,9,11,0,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167720 : Forces 14 118 15 [1,4,0,3,0,9,11,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167721 : Forces 14 118 15 [1,4,14,3,0,9,11,12,10,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step167722 : Forces 14 118 15 [1,4,0,3,14,9,11,12,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step167723 : Forces 14 118 15 [1,4,0,3,0,9,11,12,10,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step149680 : Forces 14 118 14 [1,4,0,3,0,9,11,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step167720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167721⟩, True.intro⟩, step167722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111173 : Forces 14 118 13 [1,4,0,3,0,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149680
  decide +kernel

theorem step111174 : Forces 14 118 13 [1,4,0,3,0,9,11,0,10,12,7,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step64215 : Forces 14 118 12 [1,4,0,3,0,9,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111171⟩, True.intro⟩, step111172⟩, True.intro⟩, True.intro⟩, step111173⟩, True.intro⟩, step111174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111175 : Forces 14 118 13 [1,4,0,3,0,9,0,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111176 : Forces 14 118 13 [1,4,12,3,0,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111177 : Forces 14 118 13 [1,4,0,3,12,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111178 : Forces 14 118 13 [1,4,0,3,0,9,12,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111179 : Forces 14 118 13 [1,4,0,3,0,9,0,11,10,12,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step64216 : Forces 14 118 12 [1,4,0,3,0,9,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111176⟩, True.intro⟩, step111177⟩, True.intro⟩, step111178⟩, True.intro⟩, True.intro⟩, step111179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64217 : Forces 14 118 12 [1,4,0,3,0,9,0,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step33562 : Forces 14 118 11 [1,4,0,3,0,9,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step64212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64213⟩, True.intro⟩, step64214⟩, True.intro⟩, step64215⟩, step64216⟩, True.intro⟩, step64217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33563 : Forces 14 118 11 [1,4,0,3,0,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 9998 [(222,p 0x1b5d524e622394834518828c2),(445,p 0x1b55320e61e39482c418820c2),(222,p 0x1b55320e61e394824418820c2),(444,p 0x174d120e61e394824418820c2),(111,p 0x174d120e61a314824418820c2)] ?_
  decide +kernel

theorem step17865 : Forces 14 118 10 [1,4,0,3,0,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step33557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33558⟩, True.intro⟩, step33559⟩, True.intro⟩, step33560⟩, step33561⟩, step33562⟩, step33563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33564 : Forces 14 118 11 [1,4,0,3,0,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33565 : Forces 14 118 11 [1,4,10,3,0,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33566 : Forces 14 118 11 [1,4,0,3,10,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33567 : Forces 14 118 11 [1,4,0,3,0,10,9,0,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step64218 : Forces 14 118 12 [1,4,0,3,0,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step64219 : Forces 14 118 12 [1,4,11,3,0,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64220 : Forces 14 118 12 [1,4,0,3,11,0,9,10,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b64a4a04a4e44731439882c518828c2),(1,p 0x5494a4318c),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step111180 : Forces 14 118 13 [1,4,0,3,0,11,9,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111181 : Forces 14 118 13 [1,4,12,3,0,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111182 : Forces 14 118 13 [1,4,0,3,12,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167724 : Forces 14 118 15 [1,4,0,3,0,11,9,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167725 : Forces 14 118 15 [1,4,14,3,0,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step183124 : Forces 14 118 17 [1,4,0,3,14,11,9,10,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183125 : Forces 14 118 17 [1,4,16,3,14,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step183126 : Forces 14 118 17 [1,4,0,3,14,11,9,10,12,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177445 : Forces 14 118 16 [1,4,0,3,14,11,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step183124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167726 : Forces 14 118 15 [1,4,0,3,14,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177445
  decide +kernel

theorem step167727 : Forces 14 118 15 [1,4,0,3,0,11,9,10,12,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step149681 : Forces 14 118 14 [1,4,0,3,0,11,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step167724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167725⟩, True.intro⟩, step167726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111183 : Forces 14 118 13 [1,4,0,3,0,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149681
  decide +kernel

theorem step111184 : Forces 14 118 13 [1,4,0,3,0,11,9,10,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64221 : Forces 14 118 12 [1,4,0,3,0,11,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step111180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111181⟩, True.intro⟩, step111182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111183⟩, step111184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111185 : Forces 14 118 13 [1,4,0,3,0,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111186 : Forces 14 118 13 [1,4,12,3,0,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111187 : Forces 14 118 13 [1,4,0,3,12,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111188 : Forces 14 118 13 [1,4,0,3,0,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111189 : Forces 14 118 13 [1,4,0,3,0,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64222 : Forces 14 118 12 [1,4,0,3,0,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step111185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111186⟩, True.intro⟩, step111187⟩, step111188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64223 : Forces 14 118 12 [1,4,0,3,0,0,9,10,0,11,7,6,2] [] Required := by
  refine priced 10004 [(455,p 0xd96940a49c9a241482c518828c2),(227,p 0xb94940949c89e39482c418820c2),(227,p 0xb94940949c89e31482c418820c2),(227,p 0xa94940949c89e314824418820c2),(228,p 0xa94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step33568 : Forces 14 118 11 [1,4,0,3,0,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step64218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64219⟩, True.intro⟩, step64220⟩, step64221⟩, True.intro⟩, True.intro⟩, step64222⟩, step64223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64224 : Forces 14 118 12 [1,4,0,3,0,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64225 : Forces 14 118 12 [1,4,11,3,0,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64226 : Forces 14 118 12 [1,4,0,3,11,0,9,0,10,0,7,6,2] [] Required := by
  refine priced 10003 [(769,p 0x1b35492e520e4c8314398834518828c2),(257,p 0x1b2d49264a0e44731439882c518828c2),(512,p 0x8420318c)] ?_
  decide +kernel

theorem step111190 : Forces 14 118 13 [1,4,0,3,0,11,9,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step111191 : Forces 14 118 13 [1,4,12,3,0,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111192 : Forces 14 118 13 [1,4,0,3,12,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167728 : Forces 14 118 15 [1,4,0,3,0,11,9,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167729 : Forces 14 118 15 [1,4,14,3,0,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step183127 : Forces 14 118 17 [1,4,0,3,14,11,9,12,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183128 : Forces 14 118 17 [1,4,16,3,14,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step183129 : Forces 14 118 17 [1,4,0,3,14,11,9,12,10,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177446 : Forces 14 118 16 [1,4,0,3,14,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step183127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167730 : Forces 14 118 15 [1,4,0,3,14,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177446
  decide +kernel

theorem step167731 : Forces 14 118 15 [1,4,0,3,0,11,9,12,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step149682 : Forces 14 118 14 [1,4,0,3,0,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step167728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167729⟩, True.intro⟩, step167730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111193 : Forces 14 118 13 [1,4,0,3,0,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149682
  decide +kernel

theorem step111194 : Forces 14 118 13 [1,4,0,3,0,11,9,0,10,12,7,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step64227 : Forces 14 118 12 [1,4,0,3,0,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111191⟩, True.intro⟩, step111192⟩, True.intro⟩, True.intro⟩, step111193⟩, True.intro⟩, step111194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111195 : Forces 14 118 13 [1,4,0,3,0,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111196 : Forces 14 118 13 [1,4,12,3,0,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111197 : Forces 14 118 13 [1,4,0,3,12,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111198 : Forces 14 118 13 [1,4,0,3,0,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111199 : Forces 14 118 13 [1,4,0,3,0,0,9,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step64228 : Forces 14 118 12 [1,4,0,3,0,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111196⟩, True.intro⟩, step111197⟩, step111198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64229 : Forces 14 118 12 [1,4,0,3,0,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step33569 : Forces 14 118 11 [1,4,0,3,0,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step64224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64225⟩, True.intro⟩, step64226⟩, step64227⟩, True.intro⟩, step64228⟩, True.intro⟩, step64229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33570 : Forces 14 118 11 [1,4,0,3,0,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17866 : Forces 14 118 10 [1,4,0,3,0,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step33564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33565⟩, True.intro⟩, step33566⟩, step33567⟩, True.intro⟩, step33568⟩, step33569⟩, step33570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33571 : Forces 14 118 11 [1,4,0,3,0,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step33572 : Forces 14 118 11 [1,4,10,3,0,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33573 : Forces 14 118 11 [1,4,0,3,10,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step64230 : Forces 14 118 12 [1,4,0,3,0,10,0,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64231 : Forces 14 118 12 [1,4,11,3,0,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64232 : Forces 14 118 12 [1,4,0,3,11,10,0,9,0,0,7,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step111200 : Forces 14 118 13 [1,4,0,3,0,10,11,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111201 : Forces 14 118 13 [1,4,12,3,0,10,11,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111202 : Forces 14 118 13 [1,4,0,3,12,10,11,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111203 : Forces 14 118 13 [1,4,0,3,0,10,11,9,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111204 : Forces 14 118 13 [1,4,0,3,0,10,11,9,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step64233 : Forces 14 118 12 [1,4,0,3,0,10,11,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step111200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111201⟩, True.intro⟩, step111202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111203⟩, step111204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111205 : Forces 14 118 13 [1,4,0,3,0,10,0,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111206 : Forces 14 118 13 [1,4,12,3,0,10,0,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111207 : Forces 14 118 13 [1,4,0,3,12,10,0,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167732 : Forces 14 118 15 [1,4,0,3,0,10,12,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167733 : Forces 14 118 15 [1,4,14,3,0,10,12,9,11,0,7,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step183130 : Forces 14 118 17 [1,4,0,3,14,10,12,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183131 : Forces 14 118 17 [1,4,16,3,14,10,12,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step183132 : Forces 14 118 17 [1,4,0,3,14,10,12,9,11,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step177447 : Forces 14 118 16 [1,4,0,3,14,10,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step183130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167734 : Forces 14 118 15 [1,4,0,3,14,10,12,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177447
  decide +kernel

theorem step167735 : Forces 14 118 15 [1,4,0,3,0,10,12,9,11,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step149683 : Forces 14 118 14 [1,4,0,3,0,10,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step167732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167733⟩, True.intro⟩, step167734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111208 : Forces 14 118 13 [1,4,0,3,0,10,12,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149683
  decide +kernel

theorem step111209 : Forces 14 118 13 [1,4,0,3,0,10,0,9,11,12,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step64234 : Forces 14 118 12 [1,4,0,3,0,10,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step111205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111206⟩, True.intro⟩, step111207⟩, True.intro⟩, step111208⟩, True.intro⟩, True.intro⟩, step111209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64235 : Forces 14 118 12 [1,4,0,3,0,10,0,9,0,11,7,6,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33574 : Forces 14 118 11 [1,4,0,3,0,10,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step64230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64231⟩, True.intro⟩, step64232⟩, True.intro⟩, step64233⟩, True.intro⟩, step64234⟩, step64235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64236 : Forces 14 118 12 [1,4,0,3,0,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step64237 : Forces 14 118 12 [1,4,11,3,0,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64238 : Forces 14 118 12 [1,4,0,3,11,0,10,9,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b64a4a04a4e44731439882c518828c2),(1,p 0x5494a4318c),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step111210 : Forces 14 118 13 [1,4,0,3,0,11,10,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111211 : Forces 14 118 13 [1,4,12,3,0,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111212 : Forces 14 118 13 [1,4,0,3,12,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step111213 : Forces 14 118 13 [1,4,0,3,0,11,10,9,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step111214 : Forces 14 118 13 [1,4,0,3,0,11,10,9,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64239 : Forces 14 118 12 [1,4,0,3,0,11,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step111210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111211⟩, True.intro⟩, step111212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111213⟩, step111214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111215 : Forces 14 118 13 [1,4,0,3,0,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111216 : Forces 14 118 13 [1,4,12,3,0,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111217 : Forces 14 118 13 [1,4,0,3,12,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167736 : Forces 14 118 15 [1,4,0,3,0,12,10,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167737 : Forces 14 118 15 [1,4,14,3,0,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step183133 : Forces 14 118 17 [1,4,0,3,14,12,10,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183134 : Forces 14 118 17 [1,4,16,3,14,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step183135 : Forces 14 118 17 [1,4,0,3,14,12,10,9,11,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step177448 : Forces 14 118 16 [1,4,0,3,14,12,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step183133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167738 : Forces 14 118 15 [1,4,0,3,14,12,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177448
  decide +kernel

theorem step167739 : Forces 14 118 15 [1,4,0,3,0,12,10,9,11,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step149684 : Forces 14 118 14 [1,4,0,3,0,12,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step167736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167737⟩, True.intro⟩, step167738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111218 : Forces 14 118 13 [1,4,0,3,0,12,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149684
  decide +kernel

theorem step111219 : Forces 14 118 13 [1,4,0,3,0,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64240 : Forces 14 118 12 [1,4,0,3,0,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step111215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111216⟩, True.intro⟩, step111217⟩, step111218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64241 : Forces 14 118 12 [1,4,0,3,0,0,10,9,0,11,7,6,2] [] Required := by
  refine priced 10004 [(455,p 0xd96940a49c9a241482c518828c2),(227,p 0xb94940949c89e39482c418820c2),(227,p 0xb94940949c89e31482c418820c2),(227,p 0xa94940949c89e314824418820c2),(228,p 0xa94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step33575 : Forces 14 118 11 [1,4,0,3,0,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step64236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64237⟩, True.intro⟩, step64238⟩, step64239⟩, True.intro⟩, True.intro⟩, step64240⟩, step64241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64242 : Forces 14 118 12 [1,4,0,3,0,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step64243 : Forces 14 118 12 [1,4,11,3,0,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64244 : Forces 14 118 12 [1,4,0,3,11,0,0,9,10,0,7,6,2] [] Required := by
  refine priced 4999 [(345,p 0x1b354916a4154c8314398834518828c2),(172,p 0x1b2d4914a41344731439882c518828c2),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step111220 : Forces 14 118 13 [1,4,0,3,0,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111221 : Forces 14 118 13 [1,4,12,3,0,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111222 : Forces 14 118 13 [1,4,0,3,12,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167740 : Forces 14 118 15 [1,4,0,3,0,11,12,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167741 : Forces 14 118 15 [1,4,14,3,0,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step183136 : Forces 14 118 17 [1,4,0,3,14,11,12,9,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183137 : Forces 14 118 17 [1,4,16,3,14,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step183138 : Forces 14 118 17 [1,4,0,3,14,11,12,9,10,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177449 : Forces 14 118 16 [1,4,0,3,14,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step183136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167742 : Forces 14 118 15 [1,4,0,3,14,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177449
  decide +kernel

theorem step167743 : Forces 14 118 15 [1,4,0,3,0,11,12,9,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step149685 : Forces 14 118 14 [1,4,0,3,0,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step167740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167741⟩, True.intro⟩, step167742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111223 : Forces 14 118 13 [1,4,0,3,0,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149685
  decide +kernel

theorem step111224 : Forces 14 118 13 [1,4,0,3,0,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64245 : Forces 14 118 12 [1,4,0,3,0,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111221⟩, True.intro⟩, step111222⟩, True.intro⟩, step111223⟩, True.intro⟩, True.intro⟩, step111224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111225 : Forces 14 118 13 [1,4,0,3,0,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111226 : Forces 14 118 13 [1,4,12,3,0,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111227 : Forces 14 118 13 [1,4,0,3,12,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167744 : Forces 14 118 15 [1,4,0,3,0,12,11,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167745 : Forces 14 118 15 [1,4,14,3,0,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step183139 : Forces 14 118 17 [1,4,0,3,14,12,11,9,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183140 : Forces 14 118 17 [1,4,16,3,14,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step183141 : Forces 14 118 17 [1,4,0,3,14,12,11,9,10,16,7,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step177450 : Forces 14 118 16 [1,4,0,3,14,12,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step183139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167746 : Forces 14 118 15 [1,4,0,3,14,12,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177450
  decide +kernel

theorem step167747 : Forces 14 118 15 [1,4,0,3,0,12,11,9,10,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step149686 : Forces 14 118 14 [1,4,0,3,0,12,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step167744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167745⟩, True.intro⟩, step167746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111228 : Forces 14 118 13 [1,4,0,3,0,12,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149686
  decide +kernel

theorem step111229 : Forces 14 118 13 [1,4,0,3,0,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64246 : Forces 14 118 12 [1,4,0,3,0,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step111225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111226⟩, True.intro⟩, step111227⟩, step111228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64247 : Forces 14 118 12 [1,4,0,3,0,0,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step33576 : Forces 14 118 11 [1,4,0,3,0,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step64242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64243⟩, True.intro⟩, step64244⟩, step64245⟩, step64246⟩, True.intro⟩, True.intro⟩, step64247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33577 : Forces 14 118 11 [1,4,0,3,0,0,0,9,0,10,7,6,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35282a9a2414834518828c2),(167,p 0x1b2d282a8a241482c518828c2),(167,p 0x1529282689e31482c418820c2),(500,p 0x1529282689e314824418820c2),(166,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step17867 : Forces 14 118 10 [1,4,0,3,0,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step33571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33572⟩, True.intro⟩, step33573⟩, step33574⟩, step33575⟩, True.intro⟩, step33576⟩, step33577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33578 : Forces 14 118 11 [1,4,0,3,0,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step33579 : Forces 14 118 11 [1,4,10,3,0,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33580 : Forces 14 118 11 [1,4,0,3,10,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step64248 : Forces 14 118 12 [1,4,0,3,0,10,0,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step64249 : Forces 14 118 12 [1,4,11,3,0,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64250 : Forces 14 118 12 [1,4,0,3,11,10,0,0,9,0,7,6,2] [] Required := by
  refine priced 10005 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(624,p 0x2239ce)] ?_
  decide +kernel

theorem step64251 : Forces 14 118 12 [1,4,0,3,0,10,11,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step111230 : Forces 14 118 13 [1,4,0,3,0,10,0,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111231 : Forces 14 118 13 [1,4,12,3,0,10,0,11,9,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111232 : Forces 14 118 13 [1,4,0,3,12,10,0,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167748 : Forces 14 118 15 [1,4,0,3,0,10,12,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167749 : Forces 14 118 15 [1,4,14,3,0,10,12,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 5 7 22 ?_
  decide +kernel

theorem step183142 : Forces 14 118 17 [1,4,0,3,14,10,12,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183143 : Forces 14 118 17 [1,4,16,3,14,10,12,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step183144 : Forces 14 118 17 [1,4,0,3,14,10,12,11,9,16,7,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step177451 : Forces 14 118 16 [1,4,0,3,14,10,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167750 : Forces 14 118 15 [1,4,0,3,14,10,12,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177451
  decide +kernel

theorem step167751 : Forces 14 118 15 [1,4,0,3,0,10,12,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step149687 : Forces 14 118 14 [1,4,0,3,0,10,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step167748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167749⟩, True.intro⟩, step167750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111233 : Forces 14 118 13 [1,4,0,3,0,10,12,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149687
  decide +kernel

theorem step111234 : Forces 14 118 13 [1,4,0,3,0,10,0,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step64252 : Forces 14 118 12 [1,4,0,3,0,10,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111231⟩, True.intro⟩, step111232⟩, True.intro⟩, step111233⟩, True.intro⟩, True.intro⟩, step111234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64253 : Forces 14 118 12 [1,4,0,3,0,10,0,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33581 : Forces 14 118 11 [1,4,0,3,0,10,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step64248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64249⟩, True.intro⟩, step64250⟩, True.intro⟩, step64251⟩, step64252⟩, True.intro⟩, step64253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64254 : Forces 14 118 12 [1,4,0,3,0,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64255 : Forces 14 118 12 [1,4,11,3,0,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64256 : Forces 14 118 12 [1,4,0,3,11,0,10,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(769,p 0x1b35492e520e4c8314398834518828c2),(257,p 0x1b2d49264a0e44731439882c518828c2),(512,p 0x8420318c)] ?_
  decide +kernel

theorem step64257 : Forces 14 118 12 [1,4,0,3,0,11,10,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step111235 : Forces 14 118 13 [1,4,0,3,0,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111236 : Forces 14 118 13 [1,4,12,3,0,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111237 : Forces 14 118 13 [1,4,0,3,12,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167752 : Forces 14 118 15 [1,4,0,3,0,12,10,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167753 : Forces 14 118 15 [1,4,14,3,0,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step183145 : Forces 14 118 17 [1,4,0,3,14,12,10,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183146 : Forces 14 118 17 [1,4,16,3,14,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step183147 : Forces 14 118 17 [1,4,0,3,14,12,10,11,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step177452 : Forces 14 118 16 [1,4,0,3,14,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167754 : Forces 14 118 15 [1,4,0,3,14,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177452
  decide +kernel

theorem step167755 : Forces 14 118 15 [1,4,0,3,0,12,10,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step149688 : Forces 14 118 14 [1,4,0,3,0,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step167752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167753⟩, True.intro⟩, step167754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111238 : Forces 14 118 13 [1,4,0,3,0,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149688
  decide +kernel

theorem step111239 : Forces 14 118 13 [1,4,0,3,0,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step64258 : Forces 14 118 12 [1,4,0,3,0,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111236⟩, True.intro⟩, step111237⟩, step111238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64259 : Forces 14 118 12 [1,4,0,3,0,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33582 : Forces 14 118 11 [1,4,0,3,0,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step64254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64255⟩, True.intro⟩, step64256⟩, step64257⟩, True.intro⟩, step64258⟩, True.intro⟩, step64259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64260 : Forces 14 118 12 [1,4,0,3,0,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step64261 : Forces 14 118 12 [1,4,11,3,0,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64262 : Forces 14 118 12 [1,4,0,3,11,0,0,10,9,0,7,6,2] [] Required := by
  refine priced 4999 [(345,p 0x1b354916a4154c8314398834518828c2),(172,p 0x1b2d4914a41344731439882c518828c2),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step111240 : Forces 14 118 13 [1,4,0,3,0,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111241 : Forces 14 118 13 [1,4,12,3,0,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111242 : Forces 14 118 13 [1,4,0,3,12,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167756 : Forces 14 118 15 [1,4,0,3,0,11,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167757 : Forces 14 118 15 [1,4,14,3,0,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step183148 : Forces 14 118 17 [1,4,0,3,14,11,12,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183149 : Forces 14 118 17 [1,4,16,3,14,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step183150 : Forces 14 118 17 [1,4,0,3,14,11,12,10,9,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177453 : Forces 14 118 16 [1,4,0,3,14,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167758 : Forces 14 118 15 [1,4,0,3,14,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177453
  decide +kernel

theorem step167759 : Forces 14 118 15 [1,4,0,3,0,11,12,10,9,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step149689 : Forces 14 118 14 [1,4,0,3,0,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step167756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167757⟩, True.intro⟩, step167758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111243 : Forces 14 118 13 [1,4,0,3,0,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149689
  decide +kernel

theorem step111244 : Forces 14 118 13 [1,4,0,3,0,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64263 : Forces 14 118 12 [1,4,0,3,0,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111241⟩, True.intro⟩, step111242⟩, True.intro⟩, step111243⟩, True.intro⟩, True.intro⟩, step111244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111245 : Forces 14 118 13 [1,4,0,3,0,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step111246 : Forces 14 118 13 [1,4,12,3,0,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111247 : Forces 14 118 13 [1,4,0,3,12,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167760 : Forces 14 118 15 [1,4,0,3,0,12,11,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167761 : Forces 14 118 15 [1,4,14,3,0,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step183151 : Forces 14 118 17 [1,4,0,3,14,12,11,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183152 : Forces 14 118 17 [1,4,16,3,14,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step183153 : Forces 14 118 17 [1,4,0,3,14,12,11,10,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step177454 : Forces 14 118 16 [1,4,0,3,14,12,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step183151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167762 : Forces 14 118 15 [1,4,0,3,14,12,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177454
  decide +kernel

theorem step167763 : Forces 14 118 15 [1,4,0,3,0,12,11,10,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step149690 : Forces 14 118 14 [1,4,0,3,0,12,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step167760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167761⟩, True.intro⟩, step167762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111248 : Forces 14 118 13 [1,4,0,3,0,12,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step149690
  decide +kernel

theorem step111249 : Forces 14 118 13 [1,4,0,3,0,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64264 : Forces 14 118 12 [1,4,0,3,0,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step111245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111246⟩, True.intro⟩, step111247⟩, step111248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64265 : Forces 14 118 12 [1,4,0,3,0,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step33583 : Forces 14 118 11 [1,4,0,3,0,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step64260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64261⟩, True.intro⟩, step64262⟩, step64263⟩, step64264⟩, True.intro⟩, True.intro⟩, step64265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33584 : Forces 14 118 11 [1,4,0,3,0,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17868 : Forces 14 118 10 [1,4,0,3,0,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33579⟩, True.intro⟩, step33580⟩, step33581⟩, step33582⟩, step33583⟩, True.intro⟩, step33584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
