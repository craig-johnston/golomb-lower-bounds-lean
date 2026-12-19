import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38760 : Forces 14 118 11 [1,7,0,6,0,4,0,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step38761 : Forces 14 118 11 [1,7,10,6,0,4,0,0,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x6d74d11ce61a3148),(1,p 0x154d3447398314a),(1,p 0x154d33c7398314a)] ?_
  decide +kernel

theorem step38762 : Forces 14 118 11 [1,7,0,6,10,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step38763 : Forces 14 118 11 [1,7,0,6,0,4,10,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step73736 : Forces 14 118 12 [1,7,0,6,0,4,0,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73737 : Forces 14 118 12 [1,7,11,6,0,4,0,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step73738 : Forces 14 118 12 [1,7,0,6,11,4,0,10,0,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b6cb4a0992730839439c834618830c2),(769,p 0x2a4a523c739818c6),(1539,p 0x5494a439ce)] ?_
  decide +kernel

theorem step73739 : Forces 14 118 12 [1,7,0,6,0,4,11,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b6ca4a04a4e25262239482c418820c2),(1053,p 0xdaa4a5025271e314824418820c2),(526,p 0x94a4294a),(527,p 0x4a52)] ?_
  decide +kernel

theorem step154669 : Forces 14 118 14 [1,7,0,6,0,4,0,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154670 : Forces 14 118 14 [1,7,13,6,0,4,0,10,11,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step154671 : Forces 14 118 14 [1,7,0,6,13,4,0,10,11,0,9,3,2] [] Required := by
  refine priced 9998 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48c520992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step179244 : Forces 14 118 16 [1,7,0,6,0,4,13,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179245 : Forces 14 118 16 [1,7,15,6,0,4,13,10,11,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step179246 : Forces 14 118 16 [1,7,0,6,15,4,13,10,11,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step179247 : Forces 14 118 16 [1,7,0,6,0,4,13,10,11,15,9,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step170643 : Forces 14 118 15 [1,7,0,6,0,4,13,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step179244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179245⟩, True.intro⟩, step179246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154672 : Forces 14 118 14 [1,7,0,6,0,4,13,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170643
  decide +kernel

theorem step154673 : Forces 14 118 14 [1,7,0,6,0,4,0,10,11,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step121146 : Forces 14 118 13 [1,7,0,6,0,4,0,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step154669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154670⟩, True.intro⟩, step154671⟩, True.intro⟩, step154672⟩, True.intro⟩, True.intro⟩, step154673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73740 : Forces 14 118 12 [1,7,0,6,0,4,0,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121146
  decide +kernel

theorem step73741 : Forces 14 118 12 [1,7,0,6,0,4,0,10,0,11,9,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38764 : Forces 14 118 11 [1,7,0,6,0,4,0,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step73736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73737⟩, True.intro⟩, step73738⟩, True.intro⟩, step73739⟩, True.intro⟩, step73740⟩, step73741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73742 : Forces 14 118 12 [1,7,0,6,0,4,0,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step73743 : Forces 14 118 12 [1,7,11,6,0,4,0,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step73744 : Forces 14 118 12 [1,7,0,6,11,4,0,0,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a992730839439c834518828c2),(1,p 0x14a5113c739818c6),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step73745 : Forces 14 118 12 [1,7,0,6,0,4,11,0,10,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b35492a4a0e25061e39482c418820c2),(1053,p 0x1b2949264a0e21061e314824418820c2),(1053,p 0x8420294a)] ?_
  decide +kernel

theorem step154674 : Forces 14 118 14 [1,7,0,6,0,4,0,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154675 : Forces 14 118 14 [1,7,13,6,0,4,0,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step154676 : Forces 14 118 14 [1,7,0,6,13,4,0,11,10,0,9,3,2] [] Required := by
  refine priced 9998 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48c520992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step179248 : Forces 14 118 16 [1,7,0,6,0,4,13,11,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179249 : Forces 14 118 16 [1,7,15,6,0,4,13,11,10,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step179250 : Forces 14 118 16 [1,7,0,6,15,4,13,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step179251 : Forces 14 118 16 [1,7,0,6,0,4,13,11,10,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step170644 : Forces 14 118 15 [1,7,0,6,0,4,13,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179249⟩, True.intro⟩, step179250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154677 : Forces 14 118 14 [1,7,0,6,0,4,13,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170644
  decide +kernel

theorem step154678 : Forces 14 118 14 [1,7,0,6,0,4,0,11,10,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step121147 : Forces 14 118 13 [1,7,0,6,0,4,0,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step154674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154675⟩, True.intro⟩, step154676⟩, True.intro⟩, step154677⟩, True.intro⟩, True.intro⟩, step154678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73746 : Forces 14 118 12 [1,7,0,6,0,4,0,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121147
  decide +kernel

theorem step73747 : Forces 14 118 12 [1,7,0,6,0,4,0,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step38765 : Forces 14 118 11 [1,7,0,6,0,4,0,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step73742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73743⟩, True.intro⟩, step73744⟩, True.intro⟩, step73745⟩, step73746⟩, True.intro⟩, step73747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38766 : Forces 14 118 11 [1,7,0,6,0,4,0,0,0,10,9,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20843 : Forces 14 118 10 [1,7,0,6,0,4,0,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step38760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38761⟩, True.intro⟩, step38762⟩, True.intro⟩, step38763⟩, step38764⟩, step38765⟩, step38766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4712 : Forces 14 118 8 [1,0,7,6,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0x1b6db55324e61e314818a3122082),(833,p 0x1b6d555324e61e314818a3122082),(208,p 0xdaaaa6890730d14a4122082),(209,p 0xdaaaa678e730d14a4122082)] ?_
  decide +kernel

theorem step4713 : Forces 14 118 8 [1,0,0,6,7,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(395,p 0x1b6db5d524e610728839069a3082),(131,p 0x1b6db5d524e61072873906962882),(395,p 0x1b6db5d324e61072873906962882),(263,p 0xd94a5111ce70a1082)] ?_
  decide +kernel

theorem step4714 : Forces 14 118 8 [1,0,0,6,0,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(51,p 0x1b6db54a41c520c4c829079a3082),(102,p 0x1b6d954941c4a0c4472906922082),(26,p 0x1b6d954941c4a0c4472905922082),(510,p 0x1b6d954941c4a0c3c72905922082),(229,p 0x1b6d754941c4a0c3c72905922082),(102,p 0x1b6d554941c4a0c3c72905922082),(128,p 0x1b6d554941c4a0c3c72904922082),(51,p 0x1b6d554941c420c3c62904922082),(128,p 0x1b65554941c420c3c62904922082),(102,p 0x1b6554c941c420c3c62904922082)] ?_
  decide +kernel

theorem step11078 : Forces 14 118 9 [1,0,0,6,0,4,0,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38767 : Forces 14 118 11 [1,8,0,6,0,4,0,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step38768 : Forces 14 118 11 [1,8,10,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2a94941120e61a3148),(1,p 0xdaaa92941120e61a3148),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step38769 : Forces 14 118 11 [1,8,0,6,10,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38770 : Forces 14 118 11 [1,8,0,6,0,4,10,7,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step73748 : Forces 14 118 12 [1,8,0,6,0,4,0,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73749 : Forces 14 118 12 [1,8,11,6,0,4,0,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step73750 : Forces 14 118 12 [1,8,0,6,11,4,0,7,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step73751 : Forces 14 118 12 [1,8,0,6,0,4,11,7,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6529229481e394824418820c2)] ?_
  decide +kernel

theorem step73752 : Forces 14 118 12 [1,8,0,6,0,4,0,7,10,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121148 : Forces 14 118 13 [1,8,0,6,0,4,0,7,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121149 : Forces 14 118 13 [1,8,12,6,0,4,0,7,10,0,11,3,2] [] Required := by
  refine priced 40 [(1,p 0x365a9229482641cc3c62902946),(3,p 0x36529229482641cc3c62902946),(1,p 0x1b294914a41120e61a3148),(3,p 0xb94a49120e61a3148)] ?_
  decide +kernel

theorem step121150 : Forces 14 118 13 [1,8,0,6,12,4,0,7,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121151 : Forces 14 118 13 [1,8,0,6,0,4,12,7,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121152 : Forces 14 118 13 [1,8,0,6,0,4,0,7,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73753 : Forces 14 118 12 [1,8,0,6,0,4,0,7,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step121148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121149⟩, True.intro⟩, step121150⟩, True.intro⟩, step121151⟩, True.intro⟩, True.intro⟩, step121152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38771 : Forces 14 118 11 [1,8,0,6,0,4,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73749⟩, True.intro⟩, step73750⟩, True.intro⟩, step73751⟩, True.intro⟩, True.intro⟩, step73752⟩, step73753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38772 : Forces 14 118 11 [1,8,0,6,0,4,0,7,0,10,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x6cd5a8d9a941528e62641483c618830c2),(24,p 0x6cd5a8d9a941528e622414834618830c2),(217,p 0x6cd5a8d9a941524e622414834618830c2),(24,p 0x6cd5a8d9a941524e62241482c418820c2),(894,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step73754 : Forces 14 118 12 [1,8,0,6,0,4,0,7,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73755 : Forces 14 118 12 [1,8,11,6,0,4,0,7,0,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step73756 : Forces 14 118 12 [1,8,0,6,11,4,0,7,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73757 : Forces 14 118 12 [1,8,0,6,0,4,11,7,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121153 : Forces 14 118 13 [1,8,0,6,0,4,0,7,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121154 : Forces 14 118 13 [1,8,12,6,0,4,0,7,11,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step121155 : Forces 14 118 13 [1,8,0,6,12,4,0,7,11,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step121156 : Forces 14 118 13 [1,8,0,6,0,4,12,7,11,0,10,3,2] [] Required := by
  refine priced 13 [(1,p 0x365a9229482239482c418820c2),(1,p 0x36529229481e314824418820c2)] ?_
  decide +kernel

theorem step121157 : Forces 14 118 13 [1,8,0,6,0,4,0,7,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73758 : Forces 14 118 12 [1,8,0,6,0,4,0,7,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step121153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121154⟩, True.intro⟩, step121155⟩, True.intro⟩, step121156⟩, True.intro⟩, True.intro⟩, step121157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73759 : Forces 14 118 12 [1,8,0,6,0,4,0,7,0,11,10,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38773 : Forces 14 118 11 [1,8,0,6,0,4,0,7,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step73754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73755⟩, True.intro⟩, step73756⟩, True.intro⟩, step73757⟩, True.intro⟩, step73758⟩, step73759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20844 : Forces 14 118 10 [1,8,0,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38768⟩, True.intro⟩, step38769⟩, True.intro⟩, step38770⟩, True.intro⟩, step38771⟩, step38772⟩, step38773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11079 : Forces 14 118 9 [1,8,0,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20844
  decide +kernel

theorem step11080 : Forces 14 118 9 [1,0,8,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 10004 [(323,p 0xdb6d96941524e622394818a3162882),(483,p 0xdb6a94941320e61e314818a3122082),(162,p 0x6db54a4a0990730f18a4122082),(484,p 0x6d954a4a0990730d18a4122082),(161,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step11081 : Forces 14 118 9 [1,0,0,6,8,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11082 : Forces 14 118 9 [1,0,0,6,0,4,8,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step20845 : Forces 14 118 10 [1,0,0,6,0,4,0,7,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73760 : Forces 14 118 12 [1,9,0,6,0,4,0,7,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73761 : Forces 14 118 12 [1,9,11,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9229482649cc3c62903146)] ?_
  decide +kernel

theorem step73762 : Forces 14 118 12 [1,9,0,6,11,4,0,7,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step73763 : Forces 14 118 12 [1,9,0,6,0,4,11,7,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step73764 : Forces 14 118 12 [1,9,0,6,0,4,0,7,8,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121158 : Forces 14 118 13 [1,9,0,6,0,4,0,7,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154679 : Forces 14 118 14 [1,9,12,6,0,4,0,7,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154680 : Forces 14 118 14 [1,9,12,6,13,4,0,7,8,0,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step154681 : Forces 14 118 14 [1,9,12,6,0,4,13,7,8,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step154682 : Forces 14 118 14 [1,9,12,6,0,4,0,7,8,13,11,3,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step121159 : Forces 14 118 13 [1,9,12,6,0,4,0,7,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step154679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154680⟩, True.intro⟩, step154681⟩, True.intro⟩, True.intro⟩, step154682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121160 : Forces 14 118 13 [1,9,0,6,12,4,0,7,8,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121161 : Forces 14 118 13 [1,9,0,6,0,4,12,7,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121162 : Forces 14 118 13 [1,9,0,6,0,4,0,7,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73765 : Forces 14 118 12 [1,9,0,6,0,4,0,7,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step121158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121159⟩, True.intro⟩, step121160⟩, True.intro⟩, step121161⟩, True.intro⟩, True.intro⟩, step121162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38774 : Forces 14 118 11 [1,9,0,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73761⟩, True.intro⟩, step73762⟩, True.intro⟩, step73763⟩, True.intro⟩, True.intro⟩, step73764⟩, step73765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20846 : Forces 14 118 10 [1,9,0,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38774
  decide +kernel

theorem step20847 : Forces 14 118 10 [1,0,9,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step20848 : Forces 14 118 10 [1,0,0,6,9,4,0,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step20849 : Forces 14 118 10 [1,0,0,6,0,4,9,7,8,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20850 : Forces 14 118 10 [1,0,0,6,0,4,0,7,8,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a49cc4472906962882),(1,p 0x1b356a2641cc3c62904922082)] ?_
  decide +kernel

theorem step20851 : Forces 14 118 10 [1,0,0,6,0,4,0,7,8,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step11083 : Forces 14 118 9 [1,0,0,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20846⟩, step20847⟩, True.intro⟩, step20848⟩, True.intro⟩, step20849⟩, True.intro⟩, True.intro⟩, step20850⟩, step20851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11084 : Forces 14 118 9 [1,0,0,6,0,4,0,7,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a49cc4472906962882),(1,p 0xd9ab51529282641cc3c62904922082)] ?_
  decide +kernel

theorem step20852 : Forces 14 118 10 [1,0,0,6,0,4,0,7,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step121163 : Forces 14 118 13 [1,9,0,6,0,4,0,7,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step121164 : Forces 14 118 13 [1,9,12,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1765,p 0x36a92941120e61a3148),(588,p 0x2a99294111ce61a2948),(588,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step121165 : Forces 14 118 13 [1,9,0,6,12,4,0,7,0,0,8,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a0992730839441c834618830c2),(1,p 0x1b6cb4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step121166 : Forces 14 118 13 [1,9,0,6,0,4,12,7,0,0,8,3,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6cd4a0524e252622414834518828c2),(1072,p 0xdaa4a5025271e314824418820c2),(357,p 0x94a4294a),(714,p 0x4a52)] ?_
  decide +kernel

theorem step170645 : Forces 14 118 15 [1,9,0,6,0,4,0,7,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170646 : Forces 14 118 15 [1,9,14,6,0,4,0,7,12,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0xd94a49120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step170647 : Forces 14 118 15 [1,9,0,6,14,4,0,7,12,0,8,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48d520992730839441c834618830c2)] ?_
  decide +kernel

theorem step179252 : Forces 14 118 16 [1,9,0,6,0,4,14,7,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179253 : Forces 14 118 16 [1,9,15,6,0,4,14,7,12,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step179254 : Forces 14 118 16 [1,9,0,6,15,4,14,7,12,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179255 : Forces 14 118 16 [1,9,0,6,0,4,14,7,12,15,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step170648 : Forces 14 118 15 [1,9,0,6,0,4,14,7,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179253⟩, True.intro⟩, step179254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170649 : Forces 14 118 15 [1,9,0,6,0,4,0,7,12,14,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step154683 : Forces 14 118 14 [1,9,0,6,0,4,0,7,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step170645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170646⟩, True.intro⟩, step170647⟩, True.intro⟩, step170648⟩, True.intro⟩, True.intro⟩, step170649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121167 : Forces 14 118 13 [1,9,0,6,0,4,0,7,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154683
  decide +kernel

theorem step121168 : Forces 14 118 13 [1,9,0,6,0,4,0,7,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step73766 : Forces 14 118 12 [1,9,0,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step121163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121164⟩, True.intro⟩, step121165⟩, True.intro⟩, step121166⟩, True.intro⟩, step121167⟩, step121168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38775 : Forces 14 118 11 [1,9,0,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73766
  decide +kernel

theorem step20853 : Forces 14 118 10 [1,9,0,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step38775
  decide +kernel

theorem step20854 : Forces 14 118 10 [1,0,9,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine priced 40 [(5,p 0x36b94941324e61e314818a3122082),(1,p 0x36a92941120e61a314814a3122082),(1,p 0x4a521ce70a1082),(1,p 0x25290a1082)] ?_
  decide +kernel

theorem step20855 : Forces 14 118 10 [1,0,0,6,9,4,0,7,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step20856 : Forces 14 118 10 [1,0,0,6,0,4,9,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step20857 : Forces 14 118 10 [1,0,0,6,0,4,0,7,9,0,8,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step20858 : Forces 14 118 10 [1,0,0,6,0,4,0,7,0,9,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11085 : Forces 14 118 9 [1,0,0,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step20852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20853⟩, step20854⟩, True.intro⟩, step20855⟩, True.intro⟩, step20856⟩, True.intro⟩, step20857⟩, step20858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4715 : Forces 14 118 8 [1,0,0,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11079⟩, step11080⟩, True.intro⟩, step11081⟩, True.intro⟩, step11082⟩, True.intro⟩, step11083⟩, step11084⟩, step11085⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
