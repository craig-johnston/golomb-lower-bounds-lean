import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40919 : Forces 14 118 11 [1,6,0,0,0,0,9,8,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step40920 : Forces 14 118 11 [1,6,10,0,0,0,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step78780 : Forces 14 118 12 [1,6,0,10,0,0,9,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step78781 : Forces 14 118 12 [1,6,11,10,0,0,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step127062 : Forces 14 118 13 [1,6,0,10,11,0,9,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127063 : Forces 14 118 13 [1,6,12,10,11,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step127064 : Forces 14 118 13 [1,6,0,10,11,12,9,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127065 : Forces 14 118 13 [1,6,0,10,11,0,9,8,12,4,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step127066 : Forces 14 118 13 [1,6,0,10,11,0,9,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78782 : Forces 14 118 12 [1,6,0,10,11,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127063⟩, True.intro⟩, True.intro⟩, step127064⟩, True.intro⟩, True.intro⟩, step127065⟩, True.intro⟩, step127066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127067 : Forces 14 118 13 [1,6,0,10,0,11,9,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127068 : Forces 14 118 13 [1,6,12,10,0,11,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step157919 : Forces 14 118 14 [1,6,0,10,12,11,9,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157920 : Forces 14 118 14 [1,6,13,10,12,11,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157921 : Forces 14 118 14 [1,6,0,10,12,11,9,8,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157922 : Forces 14 118 14 [1,6,0,10,12,11,9,8,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step127069 : Forces 14 118 13 [1,6,0,10,12,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157921⟩, True.intro⟩, step157922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127070 : Forces 14 118 13 [1,6,0,10,0,11,9,8,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step127071 : Forces 14 118 13 [1,6,0,10,0,11,9,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78783 : Forces 14 118 12 [1,6,0,10,0,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127068⟩, True.intro⟩, step127069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127070⟩, True.intro⟩, step127071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78784 : Forces 14 118 12 [1,6,0,10,0,0,9,8,11,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4aa239482c518828c2),(1,p 0xd9ab50b5a489e31482c418820c2)] ?_
  decide +kernel

theorem step78785 : Forces 14 118 12 [1,6,0,10,0,0,9,8,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c89e314824418820c2),(1250,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step40921 : Forces 14 118 11 [1,6,0,10,0,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78781⟩, True.intro⟩, step78782⟩, step78783⟩, True.intro⟩, True.intro⟩, step78784⟩, True.intro⟩, step78785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78786 : Forces 14 118 12 [1,6,0,0,10,0,9,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step78787 : Forces 14 118 12 [1,6,11,0,10,0,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step127072 : Forces 14 118 13 [1,6,0,11,10,0,9,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127073 : Forces 14 118 13 [1,6,12,11,10,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step127074 : Forces 14 118 13 [1,6,0,11,10,12,9,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127075 : Forces 14 118 13 [1,6,0,11,10,0,9,8,12,4,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step127076 : Forces 14 118 13 [1,6,0,11,10,0,9,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78788 : Forces 14 118 12 [1,6,0,11,10,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127073⟩, True.intro⟩, True.intro⟩, step127074⟩, True.intro⟩, True.intro⟩, step127075⟩, True.intro⟩, step127076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127077 : Forces 14 118 13 [1,6,0,0,10,11,9,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step157923 : Forces 14 118 14 [1,6,12,0,10,11,9,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172353 : Forces 14 118 15 [1,6,12,13,10,11,9,8,0,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172354 : Forces 14 118 15 [1,6,12,13,10,11,9,8,14,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step172355 : Forces 14 118 15 [1,6,12,13,10,11,9,8,0,4,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step157924 : Forces 14 118 14 [1,6,12,13,10,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step172353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172354⟩, True.intro⟩, step172355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157925 : Forces 14 118 14 [1,6,12,0,10,11,9,8,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157926 : Forces 14 118 14 [1,6,12,0,10,11,9,8,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127078 : Forces 14 118 13 [1,6,12,0,10,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157925⟩, True.intro⟩, step157926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157927 : Forces 14 118 14 [1,6,0,12,10,11,9,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157928 : Forces 14 118 14 [1,6,13,12,10,11,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157929 : Forces 14 118 14 [1,6,0,12,10,11,9,8,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157930 : Forces 14 118 14 [1,6,0,12,10,11,9,8,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step127079 : Forces 14 118 13 [1,6,0,12,10,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157929⟩, True.intro⟩, step157930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127080 : Forces 14 118 13 [1,6,0,0,10,11,9,8,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step127081 : Forces 14 118 13 [1,6,0,0,10,11,9,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78789 : Forces 14 118 12 [1,6,0,0,10,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127078⟩, step127079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127080⟩, True.intro⟩, step127081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78790 : Forces 14 118 12 [1,6,0,0,10,0,9,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step78791 : Forces 14 118 12 [1,6,0,0,10,0,9,8,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step40922 : Forces 14 118 11 [1,6,0,0,10,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78787⟩, step78788⟩, True.intro⟩, step78789⟩, True.intro⟩, True.intro⟩, step78790⟩, True.intro⟩, step78791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78792 : Forces 14 118 12 [1,6,0,0,0,10,9,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step78793 : Forces 14 118 12 [1,6,11,0,0,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step127082 : Forces 14 118 13 [1,6,0,11,0,10,9,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127083 : Forces 14 118 13 [1,6,12,11,0,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step157931 : Forces 14 118 14 [1,6,0,11,12,10,9,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157932 : Forces 14 118 14 [1,6,13,11,12,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157933 : Forces 14 118 14 [1,6,0,11,12,10,9,8,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157934 : Forces 14 118 14 [1,6,0,11,12,10,9,8,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 13 22 ?_
  decide +kernel

theorem step127084 : Forces 14 118 13 [1,6,0,11,12,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157933⟩, True.intro⟩, step157934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127085 : Forces 14 118 13 [1,6,0,11,0,10,9,8,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step127086 : Forces 14 118 13 [1,6,0,11,0,10,9,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78794 : Forces 14 118 12 [1,6,0,11,0,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127083⟩, True.intro⟩, step127084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127085⟩, True.intro⟩, step127086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127087 : Forces 14 118 13 [1,6,0,0,11,10,9,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127088 : Forces 14 118 13 [1,6,12,0,11,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step157935 : Forces 14 118 14 [1,6,0,12,11,10,9,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157936 : Forces 14 118 14 [1,6,13,12,11,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157937 : Forces 14 118 14 [1,6,0,12,11,10,9,8,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157938 : Forces 14 118 14 [1,6,0,12,11,10,9,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step127089 : Forces 14 118 13 [1,6,0,12,11,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157937⟩, True.intro⟩, step157938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127090 : Forces 14 118 13 [1,6,0,0,11,10,9,8,12,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b40f34518828c2),(172,p 0x1b356a1ab48d2c418820c2)] ?_
  decide +kernel

theorem step127091 : Forces 14 118 13 [1,6,0,0,11,10,9,8,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78795 : Forces 14 118 12 [1,6,0,0,11,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127088⟩, step127089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127090⟩, True.intro⟩, step127091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78796 : Forces 14 118 12 [1,6,0,0,0,10,9,8,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step78797 : Forces 14 118 12 [1,6,0,0,0,10,9,8,0,4,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x2e525034d1c318818c2),(2,p 0x264a503491c318818c2),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step40923 : Forces 14 118 11 [1,6,0,0,0,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78793⟩, step78794⟩, step78795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78796⟩, True.intro⟩, step78797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40924 : Forces 14 118 11 [1,6,0,0,0,0,9,8,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41544f2c518828c2)] ?_
  decide +kernel

theorem step40925 : Forces 14 118 11 [1,6,0,0,0,0,9,8,0,4,10,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step21844 : Forces 14 118 10 [1,6,0,0,0,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40920⟩, step40921⟩, step40922⟩, step40923⟩, True.intro⟩, True.intro⟩, step40924⟩, True.intro⟩, step40925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21845 : Forces 14 118 10 [1,6,0,0,0,0,0,8,9,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21846 : Forces 14 118 10 [1,6,0,0,0,0,0,8,0,4,9,3,2] [] Required := by
  refine priced 10000 [(357,p 0x366a5055144d2c418820c2),(1429,p 0x264a5044f34b1c318818c2),(1428,p 0x4c94a089a59218c6),(1786,p 0x1a59218c6)] ?_
  decide +kernel

theorem step11745 : Forces 14 118 9 [1,6,0,0,0,0,0,0,8,4,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab49955544f34518828c2),(1,p 0x1b356a1ab4955533cd2c518828c2),(1,p 0xf34529418c6)] ?_
  decide +kernel

theorem step11746 : Forces 14 118 9 [1,6,0,0,0,0,0,0,0,4,8,3,2] [] Required := by
  refine priced 10002 [(517,p 0x6d755344f34518828c2),(62,p 0x5d54d144f2c518828c2),(27,p 0x5d54d13cd2c518828c2),(418,p 0x5d54d13cd24418820c2),(27,p 0x5d34cf3cd24418820c2),(10,p 0x4d344f34d1c318818c2),(99,p 0x4d344f34b1c318818c2),(275,p 0x4d344f3491c318818c2),(10,p 0x4d344d3491c318818c2),(79,p 0x269a269a48e18c4),(10,p 0x268a269648e18c4),(179,p 0x2689e6962108)] ?_
  decide +kernel

theorem step4948 : Forces 14 118 8 [1,0,6,0,0,0,0,0,0,4,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f1883162882),(2,p 0x366ad45554d13cd1083122082),(2,p 0x1ab5934d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21847 : Forces 14 118 10 [1,7,6,0,0,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a278c41852082902),(2,p 0x1b356a2aaa689e68841842082102),(2,p 0x356b269a279a2108)] ?_
  decide +kernel

theorem step21848 : Forces 14 118 10 [1,7,6,9,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xd9ab51b5554cf1ca40c51852882942),(357,p 0xd9ab51755544f18a40a51852882942),(715,p 0x366ad45554d13462902946),(357,p 0x2689e318c)] ?_
  decide +kernel

theorem step40926 : Forces 14 118 11 [1,7,6,0,9,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step40927 : Forces 14 118 11 [1,7,6,10,9,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step78798 : Forces 14 118 12 [1,7,6,0,9,10,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78799 : Forces 14 118 12 [1,7,6,11,9,10,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step127092 : Forces 14 118 13 [1,7,6,0,9,10,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127093 : Forces 14 118 13 [1,7,6,12,9,10,11,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180182 : Forces 14 118 16 [1,7,6,0,9,10,11,12,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180183 : Forces 14 118 16 [1,7,6,15,9,10,11,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180184 : Forces 14 118 16 [1,7,6,0,9,10,11,12,15,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180185 : Forces 14 118 16 [1,7,6,0,9,10,11,12,0,4,15,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step172356 : Forces 14 118 15 [1,7,6,0,9,10,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180184⟩, True.intro⟩, step180185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157939 : Forces 14 118 14 [1,7,6,0,9,10,11,12,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172356
  decide +kernel

theorem step127094 : Forces 14 118 13 [1,7,6,0,9,10,11,12,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157939
  decide +kernel

theorem step127095 : Forces 14 118 13 [1,7,6,0,9,10,11,0,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290710830841468a41852082902),(1,p 0x4210)] ?_
  decide +kernel

theorem step127096 : Forces 14 118 13 [1,7,6,0,9,10,11,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78800 : Forces 14 118 12 [1,7,6,0,9,10,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127094⟩, step127095⟩, True.intro⟩, step127096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127097 : Forces 14 118 13 [1,7,6,0,9,10,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127098 : Forces 14 118 13 [1,7,6,12,9,10,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step180186 : Forces 14 118 16 [1,7,6,0,9,10,12,11,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180187 : Forces 14 118 16 [1,7,6,15,9,10,12,11,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step180188 : Forces 14 118 16 [1,7,6,0,9,10,12,11,15,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180189 : Forces 14 118 16 [1,7,6,0,9,10,12,11,0,4,15,3,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step172357 : Forces 14 118 15 [1,7,6,0,9,10,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180188⟩, True.intro⟩, step180189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157940 : Forces 14 118 14 [1,7,6,0,9,10,12,11,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172357
  decide +kernel

theorem step127099 : Forces 14 118 13 [1,7,6,0,9,10,12,11,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157940
  decide +kernel

theorem step127100 : Forces 14 118 13 [1,7,6,0,9,10,0,11,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step127101 : Forces 14 118 13 [1,7,6,0,9,10,0,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step78801 : Forces 14 118 12 [1,7,6,0,9,10,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127098⟩, True.intro⟩, True.intro⟩, step127099⟩, True.intro⟩, step127100⟩, True.intro⟩, step127101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78802 : Forces 14 118 12 [1,7,6,0,9,10,0,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a990730739468a41852082902),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step78803 : Forces 14 118 12 [1,7,6,0,9,10,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40928 : Forces 14 118 11 [1,7,6,0,9,10,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78799⟩, True.intro⟩, True.intro⟩, step78800⟩, step78801⟩, step78802⟩, True.intro⟩, step78803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78804 : Forces 14 118 12 [1,7,6,0,9,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78805 : Forces 14 118 12 [1,7,6,11,9,0,10,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step127102 : Forces 14 118 13 [1,7,6,0,9,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127103 : Forces 14 118 13 [1,7,6,12,9,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180190 : Forces 14 118 16 [1,7,6,0,9,11,10,12,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180191 : Forces 14 118 16 [1,7,6,15,9,11,10,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step184569 : Forces 14 118 17 [1,7,6,0,9,11,10,12,15,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184570 : Forces 14 118 17 [1,7,6,16,9,11,10,12,15,4,0,3,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step184571 : Forces 14 118 17 [1,7,6,0,9,11,10,12,15,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180192 : Forces 14 118 16 [1,7,6,0,9,11,10,12,15,4,0,3,2] [] Required := by
  refine splitGap ?_ step184569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180193 : Forces 14 118 16 [1,7,6,0,9,11,10,12,0,4,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172358 : Forces 14 118 15 [1,7,6,0,9,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180192⟩, True.intro⟩, step180193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157941 : Forces 14 118 14 [1,7,6,0,9,11,10,12,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172358
  decide +kernel

theorem step127104 : Forces 14 118 13 [1,7,6,0,9,11,10,12,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157941
  decide +kernel

theorem step127105 : Forces 14 118 13 [1,7,6,0,9,11,10,0,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290710830841468a41852082902),(1,p 0x4210)] ?_
  decide +kernel

theorem step127106 : Forces 14 118 13 [1,7,6,0,9,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78806 : Forces 14 118 12 [1,7,6,0,9,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127104⟩, step127105⟩, True.intro⟩, step127106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127107 : Forces 14 118 13 [1,7,6,0,9,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127108 : Forces 14 118 13 [1,7,6,12,9,0,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step127109 : Forces 14 118 13 [1,7,6,0,9,12,10,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127110 : Forces 14 118 13 [1,7,6,0,9,0,10,11,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step127111 : Forces 14 118 13 [1,7,6,0,9,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78807 : Forces 14 118 12 [1,7,6,0,9,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127108⟩, True.intro⟩, step127109⟩, True.intro⟩, True.intro⟩, step127110⟩, True.intro⟩, step127111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78808 : Forces 14 118 12 [1,7,6,0,9,0,10,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step78809 : Forces 14 118 12 [1,7,6,0,9,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40929 : Forces 14 118 11 [1,7,6,0,9,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78805⟩, True.intro⟩, step78806⟩, True.intro⟩, step78807⟩, step78808⟩, True.intro⟩, step78809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78810 : Forces 14 118 12 [1,7,6,0,9,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78811 : Forces 14 118 12 [1,7,6,11,9,0,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127112 : Forces 14 118 13 [1,7,6,0,9,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127113 : Forces 14 118 13 [1,7,6,12,9,11,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step180194 : Forces 14 118 16 [1,7,6,0,9,11,12,10,0,4,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step180195 : Forces 14 118 16 [1,7,6,15,9,11,12,10,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step184572 : Forces 14 118 17 [1,7,6,0,9,11,12,10,15,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184573 : Forces 14 118 17 [1,7,6,16,9,11,12,10,15,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step184574 : Forces 14 118 17 [1,7,6,0,9,11,12,10,15,4,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step180196 : Forces 14 118 16 [1,7,6,0,9,11,12,10,15,4,0,3,2] [] Required := by
  refine splitGap ?_ step184572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180197 : Forces 14 118 16 [1,7,6,0,9,11,12,10,0,4,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step172359 : Forces 14 118 15 [1,7,6,0,9,11,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step180194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180196⟩, True.intro⟩, step180197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157942 : Forces 14 118 14 [1,7,6,0,9,11,12,10,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step172359
  decide +kernel

theorem step127114 : Forces 14 118 13 [1,7,6,0,9,11,12,10,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step157942
  decide +kernel

theorem step127115 : Forces 14 118 13 [1,7,6,0,9,11,0,10,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step127116 : Forces 14 118 13 [1,7,6,0,9,11,0,10,0,4,12,3,2] [] Required := by
  refine priced 10002 [(154,p 0x6cd4a0a92730839468c41852082902),(615,p 0x54a4a0890730739468a41842082102),(1385,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step78812 : Forces 14 118 12 [1,7,6,0,9,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127113⟩, True.intro⟩, True.intro⟩, step127114⟩, True.intro⟩, step127115⟩, True.intro⟩, step127116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127117 : Forces 14 118 13 [1,7,6,0,9,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127118 : Forces 14 118 13 [1,7,6,12,9,0,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step127119 : Forces 14 118 13 [1,7,6,0,9,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127120 : Forces 14 118 13 [1,7,6,0,9,0,11,10,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step127121 : Forces 14 118 13 [1,7,6,0,9,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78813 : Forces 14 118 12 [1,7,6,0,9,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127118⟩, True.intro⟩, step127119⟩, True.intro⟩, True.intro⟩, step127120⟩, True.intro⟩, step127121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78814 : Forces 14 118 12 [1,7,6,0,9,0,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step78815 : Forces 14 118 12 [1,7,6,0,9,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step40930 : Forces 14 118 11 [1,7,6,0,9,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78811⟩, True.intro⟩, step78812⟩, step78813⟩, True.intro⟩, step78814⟩, True.intro⟩, step78815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40931 : Forces 14 118 11 [1,7,6,0,9,0,0,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step40932 : Forces 14 118 11 [1,7,6,0,9,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21849 : Forces 14 118 10 [1,7,6,0,9,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40927⟩, True.intro⟩, step40928⟩, step40929⟩, step40930⟩, step40931⟩, True.intro⟩, step40932⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
