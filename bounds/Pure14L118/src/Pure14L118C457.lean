import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32260 : Forces 14 118 11 [1,3,0,8,0,0,6,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step32261 : Forces 14 118 11 [1,3,10,8,0,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step60306 : Forces 14 118 12 [1,3,0,8,10,0,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step60307 : Forces 14 118 12 [1,3,11,8,10,0,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step103955 : Forces 14 118 13 [1,3,0,8,10,11,6,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step103956 : Forces 14 118 13 [1,3,12,8,10,11,6,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step103957 : Forces 14 118 13 [1,3,0,8,10,11,6,9,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step143974 : Forces 14 118 14 [1,3,0,8,10,11,6,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143975 : Forces 14 118 14 [1,3,13,8,10,11,6,9,0,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143976 : Forces 14 118 14 [1,3,0,8,10,11,6,9,13,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step143977 : Forces 14 118 14 [1,3,0,8,10,11,6,9,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step103958 : Forces 14 118 13 [1,3,0,8,10,11,6,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step143974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143976⟩, True.intro⟩, step143977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103959 : Forces 14 118 13 [1,3,0,8,10,11,6,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60308 : Forces 14 118 12 [1,3,0,8,10,11,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step103955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103957⟩, step103958⟩, step103959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103960 : Forces 14 118 13 [1,3,0,8,10,0,6,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step103961 : Forces 14 118 13 [1,3,12,8,10,0,6,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step103962 : Forces 14 118 13 [1,3,0,8,10,12,6,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step103963 : Forces 14 118 13 [1,3,0,8,10,0,6,9,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step143978 : Forces 14 118 14 [1,3,0,8,10,0,6,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step143979 : Forces 14 118 14 [1,3,13,8,10,0,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143980 : Forces 14 118 14 [1,3,0,8,10,13,6,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step143981 : Forces 14 118 14 [1,3,0,8,10,0,6,9,11,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step103964 : Forces 14 118 13 [1,3,0,8,10,0,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step143978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143979⟩, True.intro⟩, True.intro⟩, step143980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60309 : Forces 14 118 12 [1,3,0,8,10,0,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step103960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103961⟩, True.intro⟩, True.intro⟩, step103962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103963⟩, step103964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103965 : Forces 14 118 13 [1,3,0,8,10,0,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step103966 : Forces 14 118 13 [1,3,12,8,10,0,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step103967 : Forces 14 118 13 [1,3,0,8,10,12,6,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step103968 : Forces 14 118 13 [1,3,0,8,10,0,6,9,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step143982 : Forces 14 118 14 [1,3,0,8,10,0,6,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step143983 : Forces 14 118 14 [1,3,13,8,10,0,6,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143984 : Forces 14 118 14 [1,3,0,8,10,13,6,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step143985 : Forces 14 118 14 [1,3,0,8,10,0,6,9,13,11,12,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step103969 : Forces 14 118 13 [1,3,0,8,10,0,6,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step143982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143983⟩, True.intro⟩, True.intro⟩, step143984⟩, True.intro⟩, True.intro⟩, step143985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60310 : Forces 14 118 12 [1,3,0,8,10,0,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103966⟩, True.intro⟩, True.intro⟩, step103967⟩, True.intro⟩, True.intro⟩, step103968⟩, True.intro⟩, step103969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60311 : Forces 14 118 12 [1,3,0,8,10,0,6,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32262 : Forces 14 118 11 [1,3,0,8,10,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60307⟩, True.intro⟩, True.intro⟩, step60308⟩, True.intro⟩, True.intro⟩, step60309⟩, step60310⟩, step60311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60312 : Forces 14 118 12 [1,3,0,8,0,10,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step60313 : Forces 14 118 12 [1,3,11,8,0,10,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step103970 : Forces 14 118 13 [1,3,0,8,11,10,6,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step103971 : Forces 14 118 13 [1,3,12,8,11,10,6,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step103972 : Forces 14 118 13 [1,3,0,8,11,10,6,9,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step143986 : Forces 14 118 14 [1,3,0,8,11,10,6,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143987 : Forces 14 118 14 [1,3,13,8,11,10,6,9,0,12,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step143988 : Forces 14 118 14 [1,3,0,8,11,10,6,9,13,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step143989 : Forces 14 118 14 [1,3,0,8,11,10,6,9,0,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step103973 : Forces 14 118 13 [1,3,0,8,11,10,6,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step143986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143988⟩, True.intro⟩, step143989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103974 : Forces 14 118 13 [1,3,0,8,11,10,6,9,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60314 : Forces 14 118 12 [1,3,0,8,11,10,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step103970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103972⟩, step103973⟩, step103974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103975 : Forces 14 118 13 [1,3,0,8,0,10,6,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103976 : Forces 14 118 13 [1,3,12,8,0,10,6,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step103977 : Forces 14 118 13 [1,3,0,8,12,10,6,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step143990 : Forces 14 118 14 [1,3,0,8,0,10,6,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143991 : Forces 14 118 14 [1,3,13,8,0,10,6,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step143992 : Forces 14 118 14 [1,3,0,8,13,10,6,9,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step143993 : Forces 14 118 14 [1,3,0,8,0,10,6,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103978 : Forces 14 118 13 [1,3,0,8,0,10,6,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step143990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143991⟩, True.intro⟩, step143992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143994 : Forces 14 118 14 [1,3,0,8,0,10,6,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143995 : Forces 14 118 14 [1,3,13,8,0,10,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166260 : Forces 14 118 15 [1,3,0,8,13,10,6,9,11,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166261 : Forces 14 118 15 [1,3,14,8,13,10,6,9,11,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166262 : Forces 14 118 15 [1,3,0,8,13,10,6,9,11,14,12,5,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step143996 : Forces 14 118 14 [1,3,0,8,13,10,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step166260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143997 : Forces 14 118 14 [1,3,0,8,0,10,6,9,11,13,12,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step103979 : Forces 14 118 13 [1,3,0,8,0,10,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step143994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143995⟩, True.intro⟩, step143996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60315 : Forces 14 118 12 [1,3,0,8,0,10,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step103975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103976⟩, True.intro⟩, step103977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103978⟩, step103979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103980 : Forces 14 118 13 [1,3,0,8,0,10,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103981 : Forces 14 118 13 [1,3,12,8,0,10,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step143998 : Forces 14 118 14 [1,3,0,8,12,10,6,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143999 : Forces 14 118 14 [1,3,13,8,12,10,6,9,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step144000 : Forces 14 118 14 [1,3,0,8,12,10,6,9,13,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step144001 : Forces 14 118 14 [1,3,0,8,12,10,6,9,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103982 : Forces 14 118 13 [1,3,0,8,12,10,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step143998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144000⟩, True.intro⟩, step144001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144002 : Forces 14 118 14 [1,3,0,8,0,10,6,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144003 : Forces 14 118 14 [1,3,13,8,0,10,6,9,12,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144004 : Forces 14 118 14 [1,3,0,8,13,10,6,9,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144005 : Forces 14 118 14 [1,3,0,8,0,10,6,9,12,11,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step103983 : Forces 14 118 13 [1,3,0,8,0,10,6,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144003⟩, True.intro⟩, step144004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144006 : Forces 14 118 14 [1,3,0,8,0,10,6,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step144007 : Forces 14 118 14 [1,3,13,8,0,10,6,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144008 : Forces 14 118 14 [1,3,0,8,13,10,6,9,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step144009 : Forces 14 118 14 [1,3,0,8,0,10,6,9,13,11,12,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step103984 : Forces 14 118 13 [1,3,0,8,0,10,6,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step144006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144007⟩, True.intro⟩, step144008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60316 : Forces 14 118 12 [1,3,0,8,0,10,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103981⟩, True.intro⟩, step103982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103983⟩, True.intro⟩, step103984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60317 : Forces 14 118 12 [1,3,0,8,0,10,6,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32263 : Forces 14 118 11 [1,3,0,8,0,10,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60313⟩, True.intro⟩, step60314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60315⟩, step60316⟩, step60317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60318 : Forces 14 118 12 [1,3,0,8,0,0,6,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step60319 : Forces 14 118 12 [1,3,11,8,0,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step60320 : Forces 14 118 12 [1,3,0,8,11,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step103985 : Forces 14 118 13 [1,3,0,8,0,11,6,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103986 : Forces 14 118 13 [1,3,12,8,0,11,6,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step144010 : Forces 14 118 14 [1,3,0,8,12,11,6,9,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144011 : Forces 14 118 14 [1,3,13,8,12,11,6,9,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step144012 : Forces 14 118 14 [1,3,0,8,12,11,6,9,10,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144013 : Forces 14 118 14 [1,3,0,8,12,11,6,9,10,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103987 : Forces 14 118 13 [1,3,0,8,12,11,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step144010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144012⟩, step144013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144014 : Forces 14 118 14 [1,3,0,8,0,11,6,9,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144015 : Forces 14 118 14 [1,3,13,8,0,11,6,9,10,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step166263 : Forces 14 118 15 [1,3,0,8,13,11,6,9,10,12,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166264 : Forces 14 118 15 [1,3,14,8,13,11,6,9,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step166265 : Forces 14 118 15 [1,3,0,8,13,11,6,9,10,12,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step144016 : Forces 14 118 14 [1,3,0,8,13,11,6,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step166263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144017 : Forces 14 118 14 [1,3,0,8,0,11,6,9,10,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step103988 : Forces 14 118 13 [1,3,0,8,0,11,6,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144015⟩, True.intro⟩, step144016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103989 : Forces 14 118 13 [1,3,0,8,0,11,6,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60321 : Forces 14 118 12 [1,3,0,8,0,11,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103986⟩, True.intro⟩, step103987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103988⟩, step103989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103990 : Forces 14 118 13 [1,3,0,8,0,0,6,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step103991 : Forces 14 118 13 [1,3,12,8,0,0,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step103992 : Forces 14 118 13 [1,3,0,8,12,0,6,9,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step144018 : Forces 14 118 14 [1,3,0,8,0,12,6,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144019 : Forces 14 118 14 [1,3,13,8,0,12,6,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step144020 : Forces 14 118 14 [1,3,0,8,13,12,6,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144021 : Forces 14 118 14 [1,3,0,8,0,12,6,9,10,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103993 : Forces 14 118 13 [1,3,0,8,0,12,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144019⟩, True.intro⟩, step144020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103994 : Forces 14 118 13 [1,3,0,8,0,0,6,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60322 : Forces 14 118 12 [1,3,0,8,0,0,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step103990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103991⟩, True.intro⟩, step103992⟩, step103993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103995 : Forces 14 118 13 [1,3,0,8,0,0,6,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step103996 : Forces 14 118 13 [1,3,12,8,0,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144022 : Forces 14 118 14 [1,3,0,8,12,0,6,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144023 : Forces 14 118 14 [1,3,13,8,12,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144024 : Forces 14 118 14 [1,3,0,8,12,13,6,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144025 : Forces 14 118 14 [1,3,0,8,12,0,6,9,10,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step103997 : Forces 14 118 13 [1,3,0,8,12,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step144022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144023⟩, True.intro⟩, True.intro⟩, step144024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103998 : Forces 14 118 13 [1,3,0,8,0,12,6,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103999 : Forces 14 118 13 [1,3,0,8,0,0,6,9,10,12,11,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step60323 : Forces 14 118 12 [1,3,0,8,0,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step103995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103996⟩, True.intro⟩, step103997⟩, step103998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32264 : Forces 14 118 11 [1,3,0,8,0,0,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60319⟩, True.intro⟩, step60320⟩, step60321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60322⟩, step60323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60324 : Forces 14 118 12 [1,3,0,8,0,0,6,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step60325 : Forces 14 118 12 [1,3,11,8,0,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step104000 : Forces 14 118 13 [1,3,0,8,11,0,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104001 : Forces 14 118 13 [1,3,12,8,11,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step144026 : Forces 14 118 14 [1,3,0,8,11,12,6,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144027 : Forces 14 118 14 [1,3,13,8,11,12,6,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step144028 : Forces 14 118 14 [1,3,0,8,11,12,6,9,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144029 : Forces 14 118 14 [1,3,0,8,11,12,6,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104002 : Forces 14 118 13 [1,3,0,8,11,12,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144028⟩, True.intro⟩, step144029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104003 : Forces 14 118 13 [1,3,0,8,11,0,6,9,12,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104004 : Forces 14 118 13 [1,3,0,8,11,0,6,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60326 : Forces 14 118 12 [1,3,0,8,11,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104001⟩, True.intro⟩, True.intro⟩, step104002⟩, True.intro⟩, True.intro⟩, step104003⟩, True.intro⟩, step104004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104005 : Forces 14 118 13 [1,3,0,8,0,11,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104006 : Forces 14 118 13 [1,3,12,8,0,11,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step144030 : Forces 14 118 14 [1,3,0,8,12,11,6,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144031 : Forces 14 118 14 [1,3,13,8,12,11,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144032 : Forces 14 118 14 [1,3,0,8,12,11,6,9,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144033 : Forces 14 118 14 [1,3,0,8,12,11,6,9,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104007 : Forces 14 118 13 [1,3,0,8,12,11,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144032⟩, True.intro⟩, step144033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144034 : Forces 14 118 14 [1,3,0,8,0,11,6,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144035 : Forces 14 118 14 [1,3,13,8,0,11,6,9,12,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144036 : Forces 14 118 14 [1,3,0,8,13,11,6,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144037 : Forces 14 118 14 [1,3,0,8,0,11,6,9,12,10,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step104008 : Forces 14 118 13 [1,3,0,8,0,11,6,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step144034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144035⟩, True.intro⟩, step144036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104009 : Forces 14 118 13 [1,3,0,8,0,11,6,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60327 : Forces 14 118 12 [1,3,0,8,0,11,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104006⟩, True.intro⟩, step104007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104008⟩, True.intro⟩, step104009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104010 : Forces 14 118 13 [1,3,0,8,0,0,6,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104011 : Forces 14 118 13 [1,3,12,8,0,0,6,9,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step104012 : Forces 14 118 13 [1,3,0,8,12,0,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144038 : Forces 14 118 14 [1,3,0,8,0,12,6,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144039 : Forces 14 118 14 [1,3,13,8,0,12,6,9,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step144040 : Forces 14 118 14 [1,3,0,8,13,12,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144041 : Forces 14 118 14 [1,3,0,8,0,12,6,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104013 : Forces 14 118 13 [1,3,0,8,0,12,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step144038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144039⟩, True.intro⟩, step144040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104014 : Forces 14 118 13 [1,3,0,8,0,0,6,9,11,10,12,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step60328 : Forces 14 118 12 [1,3,0,8,0,0,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104011⟩, True.intro⟩, step104012⟩, step104013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104015 : Forces 14 118 13 [1,3,0,8,0,0,6,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step104016 : Forces 14 118 13 [1,3,12,8,0,0,6,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144042 : Forces 14 118 14 [1,3,0,8,12,0,6,9,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144043 : Forces 14 118 14 [1,3,13,8,12,0,6,9,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144044 : Forces 14 118 14 [1,3,0,8,12,13,6,9,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step144045 : Forces 14 118 14 [1,3,0,8,12,0,6,9,13,10,11,5,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step104017 : Forces 14 118 13 [1,3,0,8,12,0,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step144042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144043⟩, True.intro⟩, True.intro⟩, step144044⟩, True.intro⟩, True.intro⟩, step144045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104018 : Forces 14 118 13 [1,3,0,8,0,12,6,9,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104019 : Forces 14 118 13 [1,3,0,8,0,0,6,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60329 : Forces 14 118 12 [1,3,0,8,0,0,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step104015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104016⟩, True.intro⟩, step104017⟩, step104018⟩, True.intro⟩, True.intro⟩, step104019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32265 : Forces 14 118 11 [1,3,0,8,0,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60325⟩, True.intro⟩, step60326⟩, step60327⟩, True.intro⟩, True.intro⟩, step60328⟩, True.intro⟩, step60329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32266 : Forces 14 118 11 [1,3,0,8,0,0,6,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17428 : Forces 14 118 10 [1,3,0,8,0,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32261⟩, True.intro⟩, step32262⟩, step32263⟩, True.intro⟩, True.intro⟩, step32264⟩, step32265⟩, step32266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32267 : Forces 14 118 11 [1,3,0,8,0,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32268 : Forces 14 118 11 [1,3,10,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6db2d492a520e44f18a40a51852882942),(1,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step60330 : Forces 14 118 12 [1,3,0,8,10,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60331 : Forces 14 118 12 [1,3,11,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step104020 : Forces 14 118 13 [1,3,0,8,10,11,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104021 : Forces 14 118 13 [1,3,12,8,10,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step104022 : Forces 14 118 13 [1,3,0,8,10,11,6,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step104023 : Forces 14 118 13 [1,3,0,8,10,11,6,0,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step104024 : Forces 14 118 13 [1,3,0,8,10,11,6,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60332 : Forces 14 118 12 [1,3,0,8,10,11,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104022⟩, True.intro⟩, step104023⟩, step104024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104025 : Forces 14 118 13 [1,3,0,8,10,0,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104026 : Forces 14 118 13 [1,3,12,8,10,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step104027 : Forces 14 118 13 [1,3,0,8,10,12,6,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104028 : Forces 14 118 13 [1,3,0,8,10,0,6,11,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104029 : Forces 14 118 13 [1,3,0,8,10,0,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60333 : Forces 14 118 12 [1,3,0,8,10,0,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104026⟩, True.intro⟩, True.intro⟩, step104027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104028⟩, step104029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60334 : Forces 14 118 12 [1,3,0,8,10,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60335 : Forces 14 118 12 [1,3,0,8,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32269 : Forces 14 118 11 [1,3,0,8,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60331⟩, True.intro⟩, True.intro⟩, step60332⟩, True.intro⟩, step60333⟩, True.intro⟩, step60334⟩, step60335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60336 : Forces 14 118 12 [1,3,0,8,0,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60337 : Forces 14 118 12 [1,3,11,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step104030 : Forces 14 118 13 [1,3,0,8,11,10,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104031 : Forces 14 118 13 [1,3,12,8,11,10,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104032 : Forces 14 118 13 [1,3,0,8,11,10,6,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step104033 : Forces 14 118 13 [1,3,0,8,11,10,6,0,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step104034 : Forces 14 118 13 [1,3,0,8,11,10,6,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60338 : Forces 14 118 12 [1,3,0,8,11,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104032⟩, True.intro⟩, step104033⟩, step104034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104035 : Forces 14 118 13 [1,3,0,8,0,10,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104036 : Forces 14 118 13 [1,3,12,8,0,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step104037 : Forces 14 118 13 [1,3,0,8,12,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144046 : Forces 14 118 14 [1,3,0,8,0,10,6,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144047 : Forces 14 118 14 [1,3,13,8,0,10,6,11,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step144048 : Forces 14 118 14 [1,3,0,8,13,10,6,11,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144049 : Forces 14 118 14 [1,3,0,8,0,10,6,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104038 : Forces 14 118 13 [1,3,0,8,0,10,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144047⟩, True.intro⟩, step144048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104039 : Forces 14 118 13 [1,3,0,8,0,10,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60339 : Forces 14 118 12 [1,3,0,8,0,10,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104036⟩, True.intro⟩, step104037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104038⟩, step104039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104040 : Forces 14 118 13 [1,3,0,8,0,10,6,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104041 : Forces 14 118 13 [1,3,12,8,0,10,6,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step104042 : Forces 14 118 13 [1,3,0,8,12,10,6,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step144050 : Forces 14 118 14 [1,3,0,8,0,10,6,12,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144051 : Forces 14 118 14 [1,3,13,8,0,10,6,12,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144052 : Forces 14 118 14 [1,3,0,8,13,10,6,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144053 : Forces 14 118 14 [1,3,0,8,0,10,6,12,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104043 : Forces 14 118 13 [1,3,0,8,0,10,6,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144051⟩, True.intro⟩, step144052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104044 : Forces 14 118 13 [1,3,0,8,0,10,6,0,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60340 : Forces 14 118 12 [1,3,0,8,0,10,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104041⟩, True.intro⟩, step104042⟩, True.intro⟩, True.intro⟩, step104043⟩, True.intro⟩, True.intro⟩, step104044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60341 : Forces 14 118 12 [1,3,0,8,0,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32270 : Forces 14 118 11 [1,3,0,8,0,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60337⟩, True.intro⟩, step60338⟩, True.intro⟩, True.intro⟩, step60339⟩, True.intro⟩, step60340⟩, step60341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60342 : Forces 14 118 12 [1,3,0,8,0,0,6,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step60343 : Forces 14 118 12 [1,3,11,8,0,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step60344 : Forces 14 118 12 [1,3,0,8,11,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step104045 : Forces 14 118 13 [1,3,0,8,0,11,6,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104046 : Forces 14 118 13 [1,3,12,8,0,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144054 : Forces 14 118 14 [1,3,0,8,12,11,6,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144055 : Forces 14 118 14 [1,3,13,8,12,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step144056 : Forces 14 118 14 [1,3,0,8,12,11,6,10,9,13,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step144057 : Forces 14 118 14 [1,3,0,8,12,11,6,10,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104047 : Forces 14 118 13 [1,3,0,8,12,11,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step144054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144056⟩, step144057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144058 : Forces 14 118 14 [1,3,0,8,0,11,6,10,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144059 : Forces 14 118 14 [1,3,13,8,0,11,6,10,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step144060 : Forces 14 118 14 [1,3,0,8,13,11,6,10,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144061 : Forces 14 118 14 [1,3,0,8,0,11,6,10,9,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step104048 : Forces 14 118 13 [1,3,0,8,0,11,6,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144059⟩, True.intro⟩, step144060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104049 : Forces 14 118 13 [1,3,0,8,0,11,6,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60345 : Forces 14 118 12 [1,3,0,8,0,11,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104046⟩, True.intro⟩, step104047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104048⟩, step104049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104050 : Forces 14 118 13 [1,3,0,8,0,0,6,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104051 : Forces 14 118 13 [1,3,12,8,0,0,6,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step104052 : Forces 14 118 13 [1,3,0,8,12,0,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step144062 : Forces 14 118 14 [1,3,0,8,0,12,6,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144063 : Forces 14 118 14 [1,3,13,8,0,12,6,10,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step144064 : Forces 14 118 14 [1,3,0,8,13,12,6,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step144065 : Forces 14 118 14 [1,3,0,8,0,12,6,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104053 : Forces 14 118 13 [1,3,0,8,0,12,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144063⟩, True.intro⟩, step144064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104054 : Forces 14 118 13 [1,3,0,8,0,0,6,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60346 : Forces 14 118 12 [1,3,0,8,0,0,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104051⟩, True.intro⟩, step104052⟩, step104053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60347 : Forces 14 118 12 [1,3,0,8,0,0,6,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32271 : Forces 14 118 11 [1,3,0,8,0,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60343⟩, True.intro⟩, step60344⟩, step60345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60346⟩, step60347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60348 : Forces 14 118 12 [1,3,0,8,0,0,6,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60349 : Forces 14 118 12 [1,3,11,8,0,0,6,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step60350 : Forces 14 118 12 [1,3,0,8,11,0,6,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step104055 : Forces 14 118 13 [1,3,0,8,0,11,6,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144066 : Forces 14 118 14 [1,3,12,8,0,11,6,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step144067 : Forces 14 118 14 [1,3,12,8,13,11,6,0,9,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step144068 : Forces 14 118 14 [1,3,12,8,0,11,6,13,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144069 : Forces 14 118 14 [1,3,12,8,0,11,6,0,9,10,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step104056 : Forces 14 118 13 [1,3,12,8,0,11,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144067⟩, True.intro⟩, True.intro⟩, step144068⟩, True.intro⟩, True.intro⟩, step144069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104057 : Forces 14 118 13 [1,3,0,8,12,11,6,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step144070 : Forces 14 118 14 [1,3,0,8,0,11,6,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144071 : Forces 14 118 14 [1,3,13,8,0,11,6,12,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144072 : Forces 14 118 14 [1,3,0,8,13,11,6,12,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144073 : Forces 14 118 14 [1,3,0,8,0,11,6,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104058 : Forces 14 118 13 [1,3,0,8,0,11,6,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144071⟩, True.intro⟩, step144072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104059 : Forces 14 118 13 [1,3,0,8,0,11,6,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60351 : Forces 14 118 12 [1,3,0,8,0,11,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104056⟩, True.intro⟩, step104057⟩, True.intro⟩, True.intro⟩, step104058⟩, True.intro⟩, True.intro⟩, step104059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104060 : Forces 14 118 13 [1,3,0,8,0,0,6,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104061 : Forces 14 118 13 [1,3,12,8,0,0,6,11,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step104062 : Forces 14 118 13 [1,3,0,8,12,0,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144074 : Forces 14 118 14 [1,3,0,8,0,12,6,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144075 : Forces 14 118 14 [1,3,13,8,0,12,6,11,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144076 : Forces 14 118 14 [1,3,0,8,13,12,6,11,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144077 : Forces 14 118 14 [1,3,0,8,0,12,6,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104063 : Forces 14 118 13 [1,3,0,8,0,12,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144075⟩, True.intro⟩, step144076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104064 : Forces 14 118 13 [1,3,0,8,0,0,6,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60352 : Forces 14 118 12 [1,3,0,8,0,0,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104061⟩, True.intro⟩, step104062⟩, step104063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60353 : Forces 14 118 12 [1,3,0,8,0,0,6,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32272 : Forces 14 118 11 [1,3,0,8,0,0,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step60348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60349⟩, True.intro⟩, step60350⟩, step60351⟩, True.intro⟩, step60352⟩, True.intro⟩, True.intro⟩, step60353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60354 : Forces 14 118 12 [1,3,0,8,0,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60355 : Forces 14 118 12 [1,3,11,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step104065 : Forces 14 118 13 [1,3,0,8,11,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104066 : Forces 14 118 13 [1,3,12,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144078 : Forces 14 118 14 [1,3,0,8,11,12,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144079 : Forces 14 118 14 [1,3,13,8,11,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144080 : Forces 14 118 14 [1,3,0,8,11,12,6,13,9,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step144081 : Forces 14 118 14 [1,3,0,8,11,12,6,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step104067 : Forces 14 118 13 [1,3,0,8,11,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144080⟩, True.intro⟩, step144081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144082 : Forces 14 118 14 [1,3,0,8,11,0,6,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144083 : Forces 14 118 14 [1,3,13,8,11,0,6,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144084 : Forces 14 118 14 [1,3,0,8,11,13,6,12,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step144085 : Forces 14 118 14 [1,3,0,8,11,0,6,12,9,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104068 : Forces 14 118 13 [1,3,0,8,11,0,6,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144083⟩, True.intro⟩, True.intro⟩, step144084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104069 : Forces 14 118 13 [1,3,0,8,11,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60356 : Forces 14 118 12 [1,3,0,8,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step104065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104066⟩, True.intro⟩, True.intro⟩, step104067⟩, True.intro⟩, step104068⟩, True.intro⟩, step104069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60357 : Forces 14 118 12 [1,3,0,8,0,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60358 : Forces 14 118 12 [1,3,0,8,0,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step60359 : Forces 14 118 12 [1,3,0,8,0,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32273 : Forces 14 118 11 [1,3,0,8,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step60354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60355⟩, True.intro⟩, step60356⟩, step60357⟩, True.intro⟩, step60358⟩, True.intro⟩, step60359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17429 : Forces 14 118 10 [1,3,0,8,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32268⟩, True.intro⟩, step32269⟩, step32270⟩, True.intro⟩, step32271⟩, True.intro⟩, step32272⟩, step32273⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
