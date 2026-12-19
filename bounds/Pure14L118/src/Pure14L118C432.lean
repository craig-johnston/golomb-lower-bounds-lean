import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31980 : Forces 14 118 11 [1,3,0,8,0,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31981 : Forces 14 118 11 [1,3,10,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step59334 : Forces 14 118 12 [1,3,0,8,10,6,9,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step59335 : Forces 14 118 12 [1,3,11,8,10,6,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step101834 : Forces 14 118 13 [1,3,0,8,10,6,9,11,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step101835 : Forces 14 118 13 [1,3,12,8,10,6,9,11,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step101836 : Forces 14 118 13 [1,3,0,8,10,6,9,11,12,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step101837 : Forces 14 118 13 [1,3,0,8,10,6,9,11,0,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step142081 : Forces 14 118 14 [1,3,0,8,10,6,9,11,0,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step142082 : Forces 14 118 14 [1,3,13,8,10,6,9,11,0,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142083 : Forces 14 118 14 [1,3,0,8,10,6,9,11,13,0,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step142084 : Forces 14 118 14 [1,3,0,8,10,6,9,11,0,13,12,5,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step101838 : Forces 14 118 13 [1,3,0,8,10,6,9,11,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step142081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142083⟩, step142084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59336 : Forces 14 118 12 [1,3,0,8,10,6,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101836⟩, step101837⟩, step101838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101839 : Forces 14 118 13 [1,3,0,8,10,6,9,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101840 : Forces 14 118 13 [1,3,12,8,10,6,9,0,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step101841 : Forces 14 118 13 [1,3,0,8,10,6,9,12,11,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step142085 : Forces 14 118 14 [1,3,0,8,10,6,9,0,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142086 : Forces 14 118 14 [1,3,13,8,10,6,9,0,11,12,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step142087 : Forces 14 118 14 [1,3,0,8,10,6,9,13,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step142088 : Forces 14 118 14 [1,3,0,8,10,6,9,0,11,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101842 : Forces 14 118 13 [1,3,0,8,10,6,9,0,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142087⟩, True.intro⟩, True.intro⟩, step142088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142089 : Forces 14 118 14 [1,3,0,8,10,6,9,0,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142090 : Forces 14 118 14 [1,3,13,8,10,6,9,0,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142091 : Forces 14 118 14 [1,3,0,8,10,6,9,13,11,0,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step142092 : Forces 14 118 14 [1,3,0,8,10,6,9,0,11,13,12,5,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step101843 : Forces 14 118 13 [1,3,0,8,10,6,9,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step142089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142091⟩, True.intro⟩, step142092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59337 : Forces 14 118 12 [1,3,0,8,10,6,9,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step101839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101841⟩, True.intro⟩, step101842⟩, step101843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101844 : Forces 14 118 13 [1,3,0,8,10,6,9,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step101845 : Forces 14 118 13 [1,3,12,8,10,6,9,0,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142093 : Forces 14 118 14 [1,3,0,8,10,6,9,12,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142094 : Forces 14 118 14 [1,3,13,8,10,6,9,12,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step142095 : Forces 14 118 14 [1,3,0,8,10,6,9,12,13,11,0,5,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step142096 : Forces 14 118 14 [1,3,0,8,10,6,9,12,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101846 : Forces 14 118 13 [1,3,0,8,10,6,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step142093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142095⟩, True.intro⟩, step142096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142097 : Forces 14 118 14 [1,3,0,8,10,6,9,0,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142098 : Forces 14 118 14 [1,3,13,8,10,6,9,0,12,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step142099 : Forces 14 118 14 [1,3,0,8,10,6,9,13,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step142100 : Forces 14 118 14 [1,3,0,8,10,6,9,0,12,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101847 : Forces 14 118 13 [1,3,0,8,10,6,9,0,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step142097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142099⟩, True.intro⟩, True.intro⟩, step142100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142101 : Forces 14 118 14 [1,3,0,8,10,6,9,0,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36b948389418420a34518828c2),(2,p 0x1554941c420c24418820c2),(2,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step142102 : Forces 14 118 14 [1,3,13,8,10,6,9,0,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142103 : Forces 14 118 14 [1,3,0,8,10,6,9,13,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step142104 : Forces 14 118 14 [1,3,0,8,10,6,9,0,13,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step101848 : Forces 14 118 13 [1,3,0,8,10,6,9,0,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step142101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142103⟩, step142104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59338 : Forces 14 118 12 [1,3,0,8,10,6,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101846⟩, step101847⟩, True.intro⟩, step101848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59339 : Forces 14 118 12 [1,3,0,8,10,6,9,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step31982 : Forces 14 118 11 [1,3,0,8,10,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59336⟩, step59337⟩, step59338⟩, step59339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59340 : Forces 14 118 12 [1,3,0,8,0,6,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step59341 : Forces 14 118 12 [1,3,11,8,0,6,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step59342 : Forces 14 118 12 [1,3,0,8,11,6,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step101849 : Forces 14 118 13 [1,3,0,8,0,6,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step101850 : Forces 14 118 13 [1,3,12,8,0,6,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142105 : Forces 14 118 14 [1,3,0,8,12,6,9,10,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step142106 : Forces 14 118 14 [1,3,13,8,12,6,9,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142107 : Forces 14 118 14 [1,3,0,8,12,6,9,10,11,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142108 : Forces 14 118 14 [1,3,0,8,12,6,9,10,11,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step101851 : Forces 14 118 13 [1,3,0,8,12,6,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step142105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142107⟩, step142108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142109 : Forces 14 118 14 [1,3,0,8,0,6,9,10,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142110 : Forces 14 118 14 [1,3,13,8,0,6,9,10,11,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142111 : Forces 14 118 14 [1,3,0,8,13,6,9,10,11,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142112 : Forces 14 118 14 [1,3,0,8,0,6,9,10,11,12,13,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step101852 : Forces 14 118 13 [1,3,0,8,0,6,9,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142110⟩, True.intro⟩, step142111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101853 : Forces 14 118 13 [1,3,0,8,0,6,9,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59343 : Forces 14 118 12 [1,3,0,8,0,6,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step101849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101850⟩, True.intro⟩, step101851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101852⟩, step101853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101854 : Forces 14 118 13 [1,3,0,8,0,6,9,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step101855 : Forces 14 118 13 [1,3,12,8,0,6,9,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142113 : Forces 14 118 14 [1,3,0,8,12,6,9,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142114 : Forces 14 118 14 [1,3,13,8,12,6,9,10,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step142115 : Forces 14 118 14 [1,3,0,8,12,6,9,10,13,11,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142116 : Forces 14 118 14 [1,3,0,8,12,6,9,10,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step101856 : Forces 14 118 13 [1,3,0,8,12,6,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step142113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142115⟩, True.intro⟩, step142116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142117 : Forces 14 118 14 [1,3,0,8,0,6,9,10,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142118 : Forces 14 118 14 [1,3,13,8,0,6,9,10,12,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step142119 : Forces 14 118 14 [1,3,0,8,13,6,9,10,12,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step142120 : Forces 14 118 14 [1,3,0,8,0,6,9,10,12,11,13,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step101857 : Forces 14 118 13 [1,3,0,8,0,6,9,10,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step142117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142118⟩, True.intro⟩, step142119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101858 : Forces 14 118 13 [1,3,0,8,0,6,9,10,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59344 : Forces 14 118 12 [1,3,0,8,0,6,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101855⟩, True.intro⟩, step101856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101857⟩, True.intro⟩, step101858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101859 : Forces 14 118 13 [1,3,0,8,0,6,9,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step101860 : Forces 14 118 13 [1,3,12,8,0,6,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101861 : Forces 14 118 13 [1,3,0,8,12,6,9,10,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step142121 : Forces 14 118 14 [1,3,0,8,0,6,9,10,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142122 : Forces 14 118 14 [1,3,13,8,0,6,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142123 : Forces 14 118 14 [1,3,0,8,13,6,9,10,12,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step142124 : Forces 14 118 14 [1,3,0,8,0,6,9,10,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step101862 : Forces 14 118 13 [1,3,0,8,0,6,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step142121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142122⟩, True.intro⟩, step142123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142125 : Forces 14 118 14 [1,3,0,8,0,6,9,10,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142126 : Forces 14 118 14 [1,3,13,8,0,6,9,10,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142127 : Forces 14 118 14 [1,3,0,8,13,6,9,10,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step142128 : Forces 14 118 14 [1,3,0,8,0,6,9,10,13,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step101863 : Forces 14 118 13 [1,3,0,8,0,6,9,10,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step142125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142126⟩, True.intro⟩, step142127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59345 : Forces 14 118 12 [1,3,0,8,0,6,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step101859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101860⟩, True.intro⟩, step101861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101862⟩, step101863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31983 : Forces 14 118 11 [1,3,0,8,0,6,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59341⟩, True.intro⟩, step59342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59343⟩, step59344⟩, step59345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59346 : Forces 14 118 12 [1,3,0,8,0,6,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59347 : Forces 14 118 12 [1,3,11,8,0,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step101864 : Forces 14 118 13 [1,3,0,8,11,6,9,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101865 : Forces 14 118 13 [1,3,12,8,11,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step101866 : Forces 14 118 13 [1,3,0,8,11,6,9,12,10,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142129 : Forces 14 118 14 [1,3,0,8,11,6,9,0,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142130 : Forces 14 118 14 [1,3,13,8,11,6,9,0,10,12,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142131 : Forces 14 118 14 [1,3,0,8,11,6,9,13,10,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142132 : Forces 14 118 14 [1,3,0,8,11,6,9,0,10,12,13,5,2] [] Required := by
  refine collision 3 6 9 11 25 ?_
  decide +kernel

theorem step101867 : Forces 14 118 13 [1,3,0,8,11,6,9,0,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142131⟩, True.intro⟩, True.intro⟩, step142132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101868 : Forces 14 118 13 [1,3,0,8,11,6,9,0,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59348 : Forces 14 118 12 [1,3,0,8,11,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step101864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101866⟩, True.intro⟩, step101867⟩, step101868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101869 : Forces 14 118 13 [1,3,0,8,0,6,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step101870 : Forces 14 118 13 [1,3,12,8,0,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step101871 : Forces 14 118 13 [1,3,0,8,12,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142133 : Forces 14 118 14 [1,3,0,8,0,6,9,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142134 : Forces 14 118 14 [1,3,13,8,0,6,9,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142135 : Forces 14 118 14 [1,3,0,8,13,6,9,11,10,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142136 : Forces 14 118 14 [1,3,0,8,0,6,9,11,10,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101872 : Forces 14 118 13 [1,3,0,8,0,6,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142134⟩, True.intro⟩, step142135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142137 : Forces 14 118 14 [1,3,0,8,0,6,9,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142138 : Forces 14 118 14 [1,3,13,8,0,6,9,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142139 : Forces 14 118 14 [1,3,0,8,13,6,9,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142140 : Forces 14 118 14 [1,3,0,8,0,6,9,11,10,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step101873 : Forces 14 118 13 [1,3,0,8,0,6,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step142137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142138⟩, True.intro⟩, step142139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59349 : Forces 14 118 12 [1,3,0,8,0,6,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step101869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101870⟩, True.intro⟩, step101871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101872⟩, step101873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101874 : Forces 14 118 13 [1,3,0,8,0,6,9,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step101875 : Forces 14 118 13 [1,3,12,8,0,6,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142141 : Forces 14 118 14 [1,3,0,8,12,6,9,0,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142142 : Forces 14 118 14 [1,3,13,8,12,6,9,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step165893 : Forces 14 118 15 [1,3,0,8,12,6,9,13,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165894 : Forces 14 118 15 [1,3,14,8,12,6,9,13,10,11,0,5,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step165895 : Forces 14 118 15 [1,3,0,8,12,6,9,13,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step142143 : Forces 14 118 14 [1,3,0,8,12,6,9,13,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step165893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142144 : Forces 14 118 14 [1,3,0,8,12,6,9,0,10,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step101876 : Forces 14 118 13 [1,3,0,8,12,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142143⟩, True.intro⟩, True.intro⟩, step142144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101877 : Forces 14 118 13 [1,3,0,8,0,6,9,12,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step142145 : Forces 14 118 14 [1,3,0,8,0,6,9,0,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142146 : Forces 14 118 14 [1,3,13,8,0,6,9,0,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142147 : Forces 14 118 14 [1,3,0,8,13,6,9,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142148 : Forces 14 118 14 [1,3,0,8,0,6,9,13,10,11,12,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step101878 : Forces 14 118 13 [1,3,0,8,0,6,9,0,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step142145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142146⟩, True.intro⟩, step142147⟩, True.intro⟩, True.intro⟩, step142148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59350 : Forces 14 118 12 [1,3,0,8,0,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step101874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101875⟩, True.intro⟩, step101876⟩, True.intro⟩, True.intro⟩, step101877⟩, True.intro⟩, True.intro⟩, step101878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101879 : Forces 14 118 13 [1,3,0,8,0,6,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step101880 : Forces 14 118 13 [1,3,12,8,0,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101881 : Forces 14 118 13 [1,3,0,8,12,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step142149 : Forces 14 118 14 [1,3,0,8,0,6,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142150 : Forces 14 118 14 [1,3,13,8,0,6,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142151 : Forces 14 118 14 [1,3,0,8,13,6,9,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step142152 : Forces 14 118 14 [1,3,0,8,0,6,9,12,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step101882 : Forces 14 118 13 [1,3,0,8,0,6,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step142149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142150⟩, True.intro⟩, step142151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142153 : Forces 14 118 14 [1,3,0,8,0,6,9,0,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142154 : Forces 14 118 14 [1,3,13,8,0,6,9,0,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142155 : Forces 14 118 14 [1,3,0,8,13,6,9,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step142156 : Forces 14 118 14 [1,3,0,8,0,6,9,13,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step101883 : Forces 14 118 13 [1,3,0,8,0,6,9,0,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step142153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142154⟩, True.intro⟩, step142155⟩, True.intro⟩, True.intro⟩, step142156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59351 : Forces 14 118 12 [1,3,0,8,0,6,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step101879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101880⟩, True.intro⟩, step101881⟩, True.intro⟩, True.intro⟩, step101882⟩, True.intro⟩, step101883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31984 : Forces 14 118 11 [1,3,0,8,0,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59347⟩, True.intro⟩, step59348⟩, True.intro⟩, True.intro⟩, step59349⟩, True.intro⟩, step59350⟩, step59351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59352 : Forces 14 118 12 [1,3,0,8,0,6,9,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59353 : Forces 14 118 12 [1,3,11,8,0,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step101884 : Forces 14 118 13 [1,3,0,8,11,6,9,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step101885 : Forces 14 118 13 [1,3,12,8,11,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142157 : Forces 14 118 14 [1,3,0,8,11,6,9,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142158 : Forces 14 118 14 [1,3,13,8,11,6,9,12,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step142159 : Forces 14 118 14 [1,3,0,8,11,6,9,12,13,10,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step165896 : Forces 14 118 15 [1,3,0,8,11,6,9,12,0,10,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step165897 : Forces 14 118 15 [1,3,14,8,11,6,9,12,0,10,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step165898 : Forces 14 118 15 [1,3,0,8,11,6,9,12,14,10,13,5,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step142160 : Forces 14 118 14 [1,3,0,8,11,6,9,12,0,10,13,5,2] [] Required := by
  refine splitGap ?_ step165896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101886 : Forces 14 118 13 [1,3,0,8,11,6,9,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142159⟩, True.intro⟩, step142160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142161 : Forces 14 118 14 [1,3,0,8,11,6,9,0,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142162 : Forces 14 118 14 [1,3,13,8,11,6,9,0,12,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142163 : Forces 14 118 14 [1,3,0,8,11,6,9,13,12,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step165899 : Forces 14 118 15 [1,3,0,8,11,6,9,0,12,10,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step165900 : Forces 14 118 15 [1,3,14,8,11,6,9,0,12,10,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step165901 : Forces 14 118 15 [1,3,0,8,11,6,9,14,12,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step142164 : Forces 14 118 14 [1,3,0,8,11,6,9,0,12,10,13,5,2] [] Required := by
  refine splitGap ?_ step165899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101887 : Forces 14 118 13 [1,3,0,8,11,6,9,0,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142163⟩, True.intro⟩, True.intro⟩, step142164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101888 : Forces 14 118 13 [1,3,0,8,11,6,9,0,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59354 : Forces 14 118 12 [1,3,0,8,11,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step101884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101886⟩, step101887⟩, True.intro⟩, step101888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101889 : Forces 14 118 13 [1,3,0,8,0,6,9,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step101890 : Forces 14 118 13 [1,3,12,8,0,6,9,11,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step101891 : Forces 14 118 13 [1,3,0,8,12,6,9,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142165 : Forces 14 118 14 [1,3,0,8,0,6,9,11,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step165902 : Forces 14 118 15 [1,3,13,8,0,6,9,11,12,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step165903 : Forces 14 118 15 [1,3,13,8,14,6,9,11,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step165904 : Forces 14 118 15 [1,3,13,8,0,6,9,11,12,10,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step142166 : Forces 14 118 14 [1,3,13,8,0,6,9,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step165902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165905 : Forces 14 118 15 [1,3,0,8,13,6,9,11,12,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165906 : Forces 14 118 15 [1,3,14,8,13,6,9,11,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step165907 : Forces 14 118 15 [1,3,0,8,13,6,9,11,12,10,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step142167 : Forces 14 118 14 [1,3,0,8,13,6,9,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step165905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142168 : Forces 14 118 14 [1,3,0,8,0,6,9,11,12,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101892 : Forces 14 118 13 [1,3,0,8,0,6,9,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142166⟩, True.intro⟩, step142167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142169 : Forces 14 118 14 [1,3,0,8,0,6,9,11,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142170 : Forces 14 118 14 [1,3,13,8,0,6,9,11,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142171 : Forces 14 118 14 [1,3,0,8,13,6,9,11,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step165908 : Forces 14 118 15 [1,3,0,8,0,6,9,11,13,10,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165909 : Forces 14 118 15 [1,3,14,8,0,6,9,11,13,10,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step165910 : Forces 14 118 15 [1,3,0,8,14,6,9,11,13,10,12,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step142172 : Forces 14 118 14 [1,3,0,8,0,6,9,11,13,10,12,5,2] [] Required := by
  refine splitGap ?_ step165908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165909⟩, True.intro⟩, step165910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101893 : Forces 14 118 13 [1,3,0,8,0,6,9,11,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step142169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142170⟩, True.intro⟩, step142171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59355 : Forces 14 118 12 [1,3,0,8,0,6,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step101889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101890⟩, True.intro⟩, step101891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101892⟩, True.intro⟩, step101893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101894 : Forces 14 118 13 [1,3,0,8,0,6,9,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step101895 : Forces 14 118 13 [1,3,12,8,0,6,9,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142173 : Forces 14 118 14 [1,3,0,8,12,6,9,0,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142174 : Forces 14 118 14 [1,3,13,8,12,6,9,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step165911 : Forces 14 118 15 [1,3,0,8,12,6,9,13,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165912 : Forces 14 118 15 [1,3,14,8,12,6,9,13,11,10,0,5,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step165913 : Forces 14 118 15 [1,3,0,8,12,6,9,13,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step142175 : Forces 14 118 14 [1,3,0,8,12,6,9,13,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step165911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142176 : Forces 14 118 14 [1,3,0,8,12,6,9,0,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step101896 : Forces 14 118 13 [1,3,0,8,12,6,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142175⟩, True.intro⟩, True.intro⟩, step142176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101897 : Forces 14 118 13 [1,3,0,8,0,6,9,12,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step101898 : Forces 14 118 13 [1,3,0,8,0,6,9,0,11,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59356 : Forces 14 118 12 [1,3,0,8,0,6,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step101894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101895⟩, True.intro⟩, step101896⟩, True.intro⟩, True.intro⟩, step101897⟩, True.intro⟩, True.intro⟩, step101898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59357 : Forces 14 118 12 [1,3,0,8,0,6,9,0,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step31985 : Forces 14 118 11 [1,3,0,8,0,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59353⟩, True.intro⟩, step59354⟩, True.intro⟩, True.intro⟩, step59355⟩, step59356⟩, True.intro⟩, step59357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31986 : Forces 14 118 11 [1,3,0,8,0,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17371 : Forces 14 118 10 [1,3,0,8,0,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31981⟩, True.intro⟩, step31982⟩, True.intro⟩, True.intro⟩, step31983⟩, step31984⟩, step31985⟩, step31986⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
