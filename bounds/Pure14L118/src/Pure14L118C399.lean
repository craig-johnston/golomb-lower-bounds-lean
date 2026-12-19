import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31525 : Forces 14 118 11 [1,3,0,6,0,8,0,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step31526 : Forces 14 118 11 [1,3,10,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step31527 : Forces 14 118 11 [1,3,0,6,10,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step57876 : Forces 14 118 12 [1,3,0,6,0,8,10,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57877 : Forces 14 118 12 [1,3,11,6,0,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99111 : Forces 14 118 13 [1,3,0,6,11,8,10,0,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99112 : Forces 14 118 13 [1,3,12,6,11,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140056 : Forces 14 118 14 [1,3,0,6,11,8,10,12,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140057 : Forces 14 118 14 [1,3,13,6,11,8,10,12,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140058 : Forces 14 118 14 [1,3,0,6,11,8,10,12,13,0,9,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step140059 : Forces 14 118 14 [1,3,0,6,11,8,10,12,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step99113 : Forces 14 118 13 [1,3,0,6,11,8,10,12,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140058⟩, step140059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140060 : Forces 14 118 14 [1,3,0,6,11,8,10,0,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140061 : Forces 14 118 14 [1,3,13,6,11,8,10,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140062 : Forces 14 118 14 [1,3,0,6,11,8,10,13,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step140063 : Forces 14 118 14 [1,3,0,6,11,8,10,0,12,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step99114 : Forces 14 118 13 [1,3,0,6,11,8,10,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140062⟩, True.intro⟩, step140063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99115 : Forces 14 118 13 [1,3,0,6,11,8,10,0,0,12,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x174c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step57878 : Forces 14 118 12 [1,3,0,6,11,8,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99113⟩, step99114⟩, step99115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99116 : Forces 14 118 13 [1,3,0,6,0,8,10,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99117 : Forces 14 118 13 [1,3,12,6,0,8,10,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99118 : Forces 14 118 13 [1,3,0,6,12,8,10,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step140064 : Forces 14 118 14 [1,3,0,6,0,8,10,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140065 : Forces 14 118 14 [1,3,13,6,0,8,10,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140066 : Forces 14 118 14 [1,3,0,6,13,8,10,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step140067 : Forces 14 118 14 [1,3,0,6,0,8,10,11,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99119 : Forces 14 118 13 [1,3,0,6,0,8,10,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140065⟩, True.intro⟩, step140066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99120 : Forces 14 118 13 [1,3,0,6,0,8,10,11,0,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step57879 : Forces 14 118 12 [1,3,0,6,0,8,10,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99117⟩, True.intro⟩, step99118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99119⟩, step99120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99121 : Forces 14 118 13 [1,3,0,6,0,8,10,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99122 : Forces 14 118 13 [1,3,12,6,0,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99123 : Forces 14 118 13 [1,3,0,6,12,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step140068 : Forces 14 118 14 [1,3,0,6,0,8,10,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140069 : Forces 14 118 14 [1,3,13,6,0,8,10,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175814 : Forces 14 118 16 [1,3,0,6,13,8,10,12,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175815 : Forces 14 118 16 [1,3,15,6,13,8,10,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step175816 : Forces 14 118 16 [1,3,0,6,13,8,10,12,11,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step165185 : Forces 14 118 15 [1,3,0,6,13,8,10,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step175814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140070 : Forces 14 118 14 [1,3,0,6,13,8,10,12,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165185
  decide +kernel

theorem step140071 : Forces 14 118 14 [1,3,0,6,0,8,10,12,11,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99124 : Forces 14 118 13 [1,3,0,6,0,8,10,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140069⟩, True.intro⟩, step140070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99125 : Forces 14 118 13 [1,3,0,6,0,8,10,0,11,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57880 : Forces 14 118 12 [1,3,0,6,0,8,10,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step99121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99122⟩, True.intro⟩, step99123⟩, True.intro⟩, True.intro⟩, step99124⟩, True.intro⟩, step99125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57881 : Forces 14 118 12 [1,3,0,6,0,8,10,0,0,11,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0xdaa4a0e21061e394824418820c2),(1111,p 0xba6420e21061e314824418820c2),(1111,p 0x4c8420294a)] ?_
  decide +kernel

theorem step31528 : Forces 14 118 11 [1,3,0,6,0,8,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step57876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57877⟩, True.intro⟩, step57878⟩, True.intro⟩, True.intro⟩, step57879⟩, step57880⟩, step57881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57882 : Forces 14 118 12 [1,3,0,6,0,8,0,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57883 : Forces 14 118 12 [1,3,11,6,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99126 : Forces 14 118 13 [1,3,0,6,11,8,0,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99127 : Forces 14 118 13 [1,3,12,6,11,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140072 : Forces 14 118 14 [1,3,0,6,11,8,12,10,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140073 : Forces 14 118 14 [1,3,13,6,11,8,12,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175817 : Forces 14 118 16 [1,3,0,6,11,8,12,10,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175818 : Forces 14 118 16 [1,3,15,6,11,8,12,10,13,0,9,5,2] [] Required := by
  refine collision 1 5 6 9 35 ?_
  decide +kernel

theorem step175819 : Forces 14 118 16 [1,3,0,6,11,8,12,10,13,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step165186 : Forces 14 118 15 [1,3,0,6,11,8,12,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step175817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140074 : Forces 14 118 14 [1,3,0,6,11,8,12,10,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165186
  decide +kernel

theorem step140075 : Forces 14 118 14 [1,3,0,6,11,8,12,10,0,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99128 : Forces 14 118 13 [1,3,0,6,11,8,12,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140074⟩, step140075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140076 : Forces 14 118 14 [1,3,0,6,11,8,0,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140077 : Forces 14 118 14 [1,3,13,6,11,8,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175820 : Forces 14 118 16 [1,3,0,6,11,8,13,10,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175821 : Forces 14 118 16 [1,3,15,6,11,8,13,10,12,0,9,5,2] [] Required := by
  refine collision 1 5 6 9 35 ?_
  decide +kernel

theorem step175822 : Forces 14 118 16 [1,3,0,6,11,8,13,10,12,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step165187 : Forces 14 118 15 [1,3,0,6,11,8,13,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step175820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140078 : Forces 14 118 14 [1,3,0,6,11,8,13,10,12,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165187
  decide +kernel

theorem step140079 : Forces 14 118 14 [1,3,0,6,11,8,0,10,12,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99129 : Forces 14 118 13 [1,3,0,6,11,8,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140078⟩, True.intro⟩, True.intro⟩, step140079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140080 : Forces 14 118 14 [1,3,0,6,11,8,0,10,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140081 : Forces 14 118 14 [1,3,13,6,11,8,0,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140082 : Forces 14 118 14 [1,3,0,6,11,8,13,10,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step140083 : Forces 14 118 14 [1,3,0,6,11,8,0,10,13,12,9,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step99130 : Forces 14 118 13 [1,3,0,6,11,8,0,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step140080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140082⟩, True.intro⟩, step140083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57884 : Forces 14 118 12 [1,3,0,6,11,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99128⟩, True.intro⟩, step99129⟩, step99130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99131 : Forces 14 118 13 [1,3,0,6,0,8,11,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99132 : Forces 14 118 13 [1,3,12,6,0,8,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140084 : Forces 14 118 14 [1,3,0,6,12,8,11,10,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140085 : Forces 14 118 14 [1,3,13,6,12,8,11,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175823 : Forces 14 118 16 [1,3,0,6,12,8,11,10,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175824 : Forces 14 118 16 [1,3,15,6,12,8,11,10,13,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step175825 : Forces 14 118 16 [1,3,0,6,12,8,11,10,13,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step165188 : Forces 14 118 15 [1,3,0,6,12,8,11,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step175823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140086 : Forces 14 118 14 [1,3,0,6,12,8,11,10,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165188
  decide +kernel

theorem step140087 : Forces 14 118 14 [1,3,0,6,12,8,11,10,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99133 : Forces 14 118 13 [1,3,0,6,12,8,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140086⟩, step140087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140088 : Forces 14 118 14 [1,3,0,6,0,8,11,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140089 : Forces 14 118 14 [1,3,13,6,0,8,11,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140090 : Forces 14 118 14 [1,3,0,6,13,8,11,10,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step140091 : Forces 14 118 14 [1,3,0,6,0,8,11,10,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99134 : Forces 14 118 13 [1,3,0,6,0,8,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140089⟩, True.intro⟩, step140090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99135 : Forces 14 118 13 [1,3,0,6,0,8,11,10,0,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step57885 : Forces 14 118 12 [1,3,0,6,0,8,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99132⟩, True.intro⟩, step99133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99134⟩, step99135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99136 : Forces 14 118 13 [1,3,0,6,0,8,0,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99137 : Forces 14 118 13 [1,3,12,6,0,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140092 : Forces 14 118 14 [1,3,0,6,12,8,0,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140093 : Forces 14 118 14 [1,3,13,6,12,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140094 : Forces 14 118 14 [1,3,0,6,12,8,13,10,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step175826 : Forces 14 118 16 [1,3,0,6,12,8,0,10,11,13,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step175827 : Forces 14 118 16 [1,3,15,6,12,8,0,10,11,13,9,5,2] [] Required := by
  refine collision 2 5 8 11 33 ?_
  decide +kernel

theorem step175828 : Forces 14 118 16 [1,3,0,6,12,8,15,10,11,13,9,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step165189 : Forces 14 118 15 [1,3,0,6,12,8,0,10,11,13,9,5,2] [] Required := by
  refine splitGap ?_ step175826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140095 : Forces 14 118 14 [1,3,0,6,12,8,0,10,11,13,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165189
  decide +kernel

theorem step99138 : Forces 14 118 13 [1,3,0,6,12,8,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140094⟩, True.intro⟩, True.intro⟩, step140095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140096 : Forces 14 118 14 [1,3,0,6,0,8,12,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140097 : Forces 14 118 14 [1,3,13,6,0,8,12,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140098 : Forces 14 118 14 [1,3,0,6,13,8,12,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140099 : Forces 14 118 14 [1,3,0,6,0,8,12,10,11,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99139 : Forces 14 118 13 [1,3,0,6,0,8,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140097⟩, True.intro⟩, step140098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99140 : Forces 14 118 13 [1,3,0,6,0,8,0,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step57886 : Forces 14 118 12 [1,3,0,6,0,8,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step99136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99137⟩, True.intro⟩, step99138⟩, True.intro⟩, step99139⟩, True.intro⟩, True.intro⟩, step99140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99141 : Forces 14 118 13 [1,3,0,6,0,8,0,10,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99142 : Forces 14 118 13 [1,3,12,6,0,8,0,10,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99143 : Forces 14 118 13 [1,3,0,6,12,8,0,10,0,11,9,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step99144 : Forces 14 118 13 [1,3,0,6,0,8,12,10,0,11,9,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step99145 : Forces 14 118 13 [1,3,0,6,0,8,0,10,12,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57887 : Forces 14 118 12 [1,3,0,6,0,8,0,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step99141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99142⟩, True.intro⟩, step99143⟩, True.intro⟩, step99144⟩, True.intro⟩, step99145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31529 : Forces 14 118 11 [1,3,0,6,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step57882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57883⟩, True.intro⟩, step57884⟩, True.intro⟩, step57885⟩, True.intro⟩, step57886⟩, step57887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57888 : Forces 14 118 12 [1,3,0,6,0,8,0,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57889 : Forces 14 118 12 [1,3,11,6,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99146 : Forces 14 118 13 [1,3,0,6,11,8,0,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step99147 : Forces 14 118 13 [1,3,12,6,11,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140100 : Forces 14 118 14 [1,3,0,6,11,8,12,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140101 : Forces 14 118 14 [1,3,13,6,11,8,12,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140102 : Forces 14 118 14 [1,3,0,6,11,8,12,13,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step140103 : Forces 14 118 14 [1,3,0,6,11,8,12,0,10,13,9,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step99148 : Forces 14 118 13 [1,3,0,6,11,8,12,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140102⟩, True.intro⟩, step140103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140104 : Forces 14 118 14 [1,3,0,6,11,8,0,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140105 : Forces 14 118 14 [1,3,13,6,11,8,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140106 : Forces 14 118 14 [1,3,0,6,11,8,13,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step140107 : Forces 14 118 14 [1,3,0,6,11,8,0,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99149 : Forces 14 118 13 [1,3,0,6,11,8,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140106⟩, True.intro⟩, True.intro⟩, step140107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99150 : Forces 14 118 13 [1,3,0,6,11,8,0,0,10,12,9,5,2] [] Required := by
  refine priced 7 [(1,p 0x2a990730739439c82c418820c2)] ?_
  decide +kernel

theorem step57890 : Forces 14 118 12 [1,3,0,6,11,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99148⟩, step99149⟩, True.intro⟩, step99150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99151 : Forces 14 118 13 [1,3,0,6,0,8,11,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99152 : Forces 14 118 13 [1,3,12,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140108 : Forces 14 118 14 [1,3,0,6,12,8,11,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140109 : Forces 14 118 14 [1,3,13,6,12,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175829 : Forces 14 118 16 [1,3,0,6,12,8,11,13,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175830 : Forces 14 118 16 [1,3,15,6,12,8,11,13,10,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step175831 : Forces 14 118 16 [1,3,0,6,12,8,11,13,10,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step165190 : Forces 14 118 15 [1,3,0,6,12,8,11,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step175829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140110 : Forces 14 118 14 [1,3,0,6,12,8,11,13,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165190
  decide +kernel

theorem step140111 : Forces 14 118 14 [1,3,0,6,12,8,11,0,10,13,9,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step99153 : Forces 14 118 13 [1,3,0,6,12,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140110⟩, True.intro⟩, step140111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140112 : Forces 14 118 14 [1,3,0,6,0,8,11,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140113 : Forces 14 118 14 [1,3,13,6,0,8,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140114 : Forces 14 118 14 [1,3,0,6,13,8,11,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step140115 : Forces 14 118 14 [1,3,0,6,0,8,11,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99154 : Forces 14 118 13 [1,3,0,6,0,8,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140113⟩, True.intro⟩, step140114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99155 : Forces 14 118 13 [1,3,0,6,0,8,11,0,10,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57891 : Forces 14 118 12 [1,3,0,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99152⟩, True.intro⟩, step99153⟩, True.intro⟩, True.intro⟩, step99154⟩, True.intro⟩, step99155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99156 : Forces 14 118 13 [1,3,0,6,0,8,0,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99157 : Forces 14 118 13 [1,3,12,6,0,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140116 : Forces 14 118 14 [1,3,0,6,12,8,0,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140117 : Forces 14 118 14 [1,3,13,6,12,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140118 : Forces 14 118 14 [1,3,0,6,12,8,13,11,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step175832 : Forces 14 118 16 [1,3,0,6,12,8,0,11,10,13,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step175833 : Forces 14 118 16 [1,3,15,6,12,8,0,11,10,13,9,5,2] [] Required := by
  refine collision 0 5 8 12 37 ?_
  decide +kernel

theorem step175834 : Forces 14 118 16 [1,3,0,6,12,8,15,11,10,13,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step165191 : Forces 14 118 15 [1,3,0,6,12,8,0,11,10,13,9,5,2] [] Required := by
  refine splitGap ?_ step175832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140119 : Forces 14 118 14 [1,3,0,6,12,8,0,11,10,13,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165191
  decide +kernel

theorem step99158 : Forces 14 118 13 [1,3,0,6,12,8,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140118⟩, True.intro⟩, True.intro⟩, step140119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140120 : Forces 14 118 14 [1,3,0,6,0,8,12,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140121 : Forces 14 118 14 [1,3,13,6,0,8,12,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140122 : Forces 14 118 14 [1,3,0,6,13,8,12,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140123 : Forces 14 118 14 [1,3,0,6,0,8,12,11,10,13,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step99159 : Forces 14 118 13 [1,3,0,6,0,8,12,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140121⟩, True.intro⟩, step140122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99160 : Forces 14 118 13 [1,3,0,6,0,8,0,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step57892 : Forces 14 118 12 [1,3,0,6,0,8,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99157⟩, True.intro⟩, step99158⟩, True.intro⟩, step99159⟩, True.intro⟩, True.intro⟩, step99160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57893 : Forces 14 118 12 [1,3,0,6,0,8,0,0,10,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step31530 : Forces 14 118 11 [1,3,0,6,0,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step57888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57889⟩, True.intro⟩, step57890⟩, True.intro⟩, step57891⟩, step57892⟩, True.intro⟩, step57893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31531 : Forces 14 118 11 [1,3,0,6,0,8,0,0,0,10,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17271 : Forces 14 118 10 [1,3,0,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step31525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31526⟩, True.intro⟩, step31527⟩, True.intro⟩, step31528⟩, step31529⟩, step31530⟩, step31531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17272 : Forces 14 118 10 [1,3,0,6,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17273 : Forces 14 118 10 [1,3,9,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1053,p 0xdb6baa4a0e3cd14a40a51852882942),(526,p 0x1b5554c841c79a2948),(526,p 0x175534c841c79a2948),(527,p 0x5d54d121071e294a),(526,p 0x154c8420318c)] ?_
  decide +kernel

theorem step31532 : Forces 14 118 11 [1,3,0,6,9,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31533 : Forces 14 118 11 [1,3,10,6,9,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step57894 : Forces 14 118 12 [1,3,0,6,9,10,8,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step57895 : Forces 14 118 12 [1,3,11,6,9,10,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step57896 : Forces 14 118 12 [1,3,0,6,9,10,8,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step57897 : Forces 14 118 12 [1,3,0,6,9,10,8,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128308414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2),(526,p 0xb5ac4210)] ?_
  decide +kernel

theorem step57898 : Forces 14 118 12 [1,3,0,6,9,10,8,0,0,11,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad46d5290712830841442082c518828c2),(370,p 0x1b356a32a928388418420a2c518828c2)] ?_
  decide +kernel

theorem step57899 : Forces 14 118 12 [1,3,0,6,9,10,8,0,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31534 : Forces 14 118 11 [1,3,0,6,9,10,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57896⟩, step57897⟩, step57898⟩, step57899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57900 : Forces 14 118 12 [1,3,0,6,9,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step57901 : Forces 14 118 12 [1,3,11,6,9,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99161 : Forces 14 118 13 [1,3,0,6,9,11,8,10,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step99162 : Forces 14 118 13 [1,3,12,6,9,11,8,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99163 : Forces 14 118 13 [1,3,0,6,9,11,8,10,12,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step99164 : Forces 14 118 13 [1,3,0,6,9,11,8,10,0,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8d94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step99165 : Forces 14 118 13 [1,3,0,6,9,11,8,10,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57902 : Forces 14 118 12 [1,3,0,6,9,11,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99163⟩, step99164⟩, step99165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99166 : Forces 14 118 13 [1,3,0,6,9,0,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99167 : Forces 14 118 13 [1,3,12,6,9,0,8,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99168 : Forces 14 118 13 [1,3,0,6,9,12,8,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step99169 : Forces 14 118 13 [1,3,0,6,9,0,8,10,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step140124 : Forces 14 118 14 [1,3,0,6,9,0,8,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140125 : Forces 14 118 14 [1,3,13,6,9,0,8,10,11,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140126 : Forces 14 118 14 [1,3,0,6,9,13,8,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140127 : Forces 14 118 14 [1,3,0,6,9,0,8,10,11,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99170 : Forces 14 118 13 [1,3,0,6,9,0,8,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step140124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140125⟩, True.intro⟩, True.intro⟩, step140126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57903 : Forces 14 118 12 [1,3,0,6,9,0,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99167⟩, True.intro⟩, True.intro⟩, step99168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99169⟩, step99170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99171 : Forces 14 118 13 [1,3,0,6,9,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99172 : Forces 14 118 13 [1,3,12,6,9,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99173 : Forces 14 118 13 [1,3,0,6,9,12,8,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(278,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step99174 : Forces 14 118 13 [1,3,0,6,9,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step140128 : Forces 14 118 14 [1,3,0,6,9,0,8,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140129 : Forces 14 118 14 [1,3,13,6,9,0,8,10,0,11,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140130 : Forces 14 118 14 [1,3,0,6,9,13,8,10,0,11,12,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step140131 : Forces 14 118 14 [1,3,0,6,9,0,8,10,13,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step99175 : Forces 14 118 13 [1,3,0,6,9,0,8,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step140128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140129⟩, True.intro⟩, True.intro⟩, step140130⟩, True.intro⟩, True.intro⟩, step140131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57904 : Forces 14 118 12 [1,3,0,6,9,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99172⟩, True.intro⟩, True.intro⟩, step99173⟩, True.intro⟩, True.intro⟩, step99174⟩, True.intro⟩, step99175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57905 : Forces 14 118 12 [1,3,0,6,9,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31535 : Forces 14 118 11 [1,3,0,6,9,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57901⟩, True.intro⟩, True.intro⟩, step57902⟩, True.intro⟩, True.intro⟩, step57903⟩, step57904⟩, step57905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57906 : Forces 14 118 12 [1,3,0,6,9,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57907 : Forces 14 118 12 [1,3,11,6,9,0,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99176 : Forces 14 118 13 [1,3,0,6,9,11,8,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99177 : Forces 14 118 13 [1,3,12,6,9,11,8,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step99178 : Forces 14 118 13 [1,3,0,6,9,11,8,12,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step99179 : Forces 14 118 13 [1,3,0,6,9,11,8,0,10,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step99180 : Forces 14 118 13 [1,3,0,6,9,11,8,0,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57908 : Forces 14 118 12 [1,3,0,6,9,11,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99178⟩, True.intro⟩, step99179⟩, step99180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99181 : Forces 14 118 13 [1,3,0,6,9,0,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99182 : Forces 14 118 13 [1,3,12,6,9,0,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99183 : Forces 14 118 13 [1,3,0,6,9,12,8,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step99184 : Forces 14 118 13 [1,3,0,6,9,0,8,11,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99185 : Forces 14 118 13 [1,3,0,6,9,0,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57909 : Forces 14 118 12 [1,3,0,6,9,0,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99182⟩, True.intro⟩, True.intro⟩, step99183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99184⟩, step99185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57910 : Forces 14 118 12 [1,3,0,6,9,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step99186 : Forces 14 118 13 [1,3,0,6,9,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step99187 : Forces 14 118 13 [1,3,12,6,9,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step140132 : Forces 14 118 14 [1,3,0,6,9,12,8,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140133 : Forces 14 118 14 [1,3,13,6,9,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140134 : Forces 14 118 14 [1,3,0,6,9,12,8,13,10,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step140135 : Forces 14 118 14 [1,3,0,6,9,12,8,0,10,13,11,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step99188 : Forces 14 118 13 [1,3,0,6,9,12,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step140132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140134⟩, True.intro⟩, step140135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140136 : Forces 14 118 14 [1,3,0,6,9,0,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140137 : Forces 14 118 14 [1,3,13,6,9,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140138 : Forces 14 118 14 [1,3,0,6,9,13,8,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140139 : Forces 14 118 14 [1,3,0,6,9,0,8,12,10,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99189 : Forces 14 118 13 [1,3,0,6,9,0,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step140136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140137⟩, True.intro⟩, True.intro⟩, step140138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99190 : Forces 14 118 13 [1,3,0,6,9,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step57911 : Forces 14 118 12 [1,3,0,6,9,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step99186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99187⟩, True.intro⟩, True.intro⟩, step99188⟩, True.intro⟩, step99189⟩, True.intro⟩, step99190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31536 : Forces 14 118 11 [1,3,0,6,9,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57907⟩, True.intro⟩, True.intro⟩, step57908⟩, True.intro⟩, step57909⟩, True.intro⟩, step57910⟩, step57911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31537 : Forces 14 118 11 [1,3,0,6,9,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8daa520e4c831441882c518828c2),(445,p 0x6cd5a8daa520e44831439882c518828c2),(222,p 0x6cd5a8caa4a0e44831439882c518828c2),(222,p 0x16b588420318c)] ?_
  decide +kernel

theorem step31538 : Forces 14 118 11 [1,3,0,6,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17274 : Forces 14 118 10 [1,3,0,6,9,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31533⟩, True.intro⟩, True.intro⟩, step31534⟩, True.intro⟩, step31535⟩, step31536⟩, step31537⟩, step31538⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
