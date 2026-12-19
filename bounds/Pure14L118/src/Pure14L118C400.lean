import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31539 : Forces 14 118 11 [1,3,0,6,0,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31540 : Forces 14 118 11 [1,3,10,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step57912 : Forces 14 118 12 [1,3,0,6,10,9,8,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step57913 : Forces 14 118 12 [1,3,11,6,10,9,8,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57914 : Forces 14 118 12 [1,3,0,6,10,9,8,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step99191 : Forces 14 118 13 [1,3,0,6,10,9,8,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99192 : Forces 14 118 13 [1,3,12,6,10,9,8,0,11,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step99193 : Forces 14 118 13 [1,3,0,6,10,9,8,12,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step99194 : Forces 14 118 13 [1,3,0,6,10,9,8,0,11,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step99195 : Forces 14 118 13 [1,3,0,6,10,9,8,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step57915 : Forces 14 118 12 [1,3,0,6,10,9,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99193⟩, True.intro⟩, step99194⟩, step99195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99196 : Forces 14 118 13 [1,3,0,6,10,9,8,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99197 : Forces 14 118 13 [1,3,12,6,10,9,8,0,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step99198 : Forces 14 118 13 [1,3,0,6,10,9,8,12,0,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8d94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step99199 : Forces 14 118 13 [1,3,0,6,10,9,8,0,12,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step99200 : Forces 14 118 13 [1,3,0,6,10,9,8,0,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step57916 : Forces 14 118 12 [1,3,0,6,10,9,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99198⟩, step99199⟩, True.intro⟩, step99200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57917 : Forces 14 118 12 [1,3,0,6,10,9,8,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31541 : Forces 14 118 11 [1,3,0,6,10,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57914⟩, step57915⟩, step57916⟩, step57917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57918 : Forces 14 118 12 [1,3,0,6,0,9,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step57919 : Forces 14 118 12 [1,3,11,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57920 : Forces 14 118 12 [1,3,0,6,11,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step99201 : Forces 14 118 13 [1,3,0,6,0,9,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99202 : Forces 14 118 13 [1,3,12,6,0,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99203 : Forces 14 118 13 [1,3,0,6,12,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140140 : Forces 14 118 14 [1,3,0,6,0,9,8,10,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140141 : Forces 14 118 14 [1,3,13,6,0,9,8,10,11,12,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step165192 : Forces 14 118 15 [1,3,0,6,13,9,8,10,11,12,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165193 : Forces 14 118 15 [1,3,14,6,13,9,8,10,11,12,0,5,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step165194 : Forces 14 118 15 [1,3,0,6,13,9,8,10,11,12,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step140142 : Forces 14 118 14 [1,3,0,6,13,9,8,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step165192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140143 : Forces 14 118 14 [1,3,0,6,0,9,8,10,11,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99204 : Forces 14 118 13 [1,3,0,6,0,9,8,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step140140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140141⟩, True.intro⟩, step140142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99205 : Forces 14 118 13 [1,3,0,6,0,9,8,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57921 : Forces 14 118 12 [1,3,0,6,0,9,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99202⟩, True.intro⟩, step99203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99204⟩, step99205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99206 : Forces 14 118 13 [1,3,0,6,0,9,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99207 : Forces 14 118 13 [1,3,12,6,0,9,8,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99208 : Forces 14 118 13 [1,3,0,6,12,9,8,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140144 : Forces 14 118 14 [1,3,0,6,0,9,8,10,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140145 : Forces 14 118 14 [1,3,13,6,0,9,8,10,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140146 : Forces 14 118 14 [1,3,0,6,13,9,8,10,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140147 : Forces 14 118 14 [1,3,0,6,0,9,8,10,12,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99209 : Forces 14 118 13 [1,3,0,6,0,9,8,10,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step140144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140145⟩, True.intro⟩, step140146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99210 : Forces 14 118 13 [1,3,0,6,0,9,8,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57922 : Forces 14 118 12 [1,3,0,6,0,9,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99207⟩, True.intro⟩, step99208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99209⟩, True.intro⟩, step99210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57923 : Forces 14 118 12 [1,3,0,6,0,9,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31542 : Forces 14 118 11 [1,3,0,6,0,9,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57919⟩, True.intro⟩, step57920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57921⟩, step57922⟩, step57923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57924 : Forces 14 118 12 [1,3,0,6,0,9,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57925 : Forces 14 118 12 [1,3,11,6,0,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57926 : Forces 14 118 12 [1,3,0,6,11,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step99211 : Forces 14 118 13 [1,3,0,6,0,9,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99212 : Forces 14 118 13 [1,3,12,6,0,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99213 : Forces 14 118 13 [1,3,0,6,12,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140148 : Forces 14 118 14 [1,3,0,6,0,9,8,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140149 : Forces 14 118 14 [1,3,13,6,0,9,8,11,10,12,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step140150 : Forces 14 118 14 [1,3,0,6,13,9,8,11,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step165195 : Forces 14 118 15 [1,3,0,6,0,9,8,11,10,12,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165196 : Forces 14 118 15 [1,3,14,6,0,9,8,11,10,12,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step165197 : Forces 14 118 15 [1,3,0,6,14,9,8,11,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step140151 : Forces 14 118 14 [1,3,0,6,0,9,8,11,10,12,13,5,2] [] Required := by
  refine splitGap ?_ step165195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165196⟩, True.intro⟩, step165197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99214 : Forces 14 118 13 [1,3,0,6,0,9,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step140148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140149⟩, True.intro⟩, step140150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99215 : Forces 14 118 13 [1,3,0,6,0,9,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57927 : Forces 14 118 12 [1,3,0,6,0,9,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99212⟩, True.intro⟩, step99213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99214⟩, step99215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99216 : Forces 14 118 13 [1,3,0,6,0,9,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99217 : Forces 14 118 13 [1,3,12,6,0,9,8,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99218 : Forces 14 118 13 [1,3,0,6,12,9,8,0,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step140152 : Forces 14 118 14 [1,3,0,6,0,9,8,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140153 : Forces 14 118 14 [1,3,13,6,0,9,8,12,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step140154 : Forces 14 118 14 [1,3,0,6,13,9,8,12,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140155 : Forces 14 118 14 [1,3,0,6,0,9,8,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99219 : Forces 14 118 13 [1,3,0,6,0,9,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step140152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140153⟩, True.intro⟩, step140154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99220 : Forces 14 118 13 [1,3,0,6,0,9,8,0,10,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57928 : Forces 14 118 12 [1,3,0,6,0,9,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step99216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99217⟩, True.intro⟩, step99218⟩, True.intro⟩, True.intro⟩, step99219⟩, True.intro⟩, True.intro⟩, step99220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99221 : Forces 14 118 13 [1,3,0,6,0,9,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99222 : Forces 14 118 13 [1,3,12,6,0,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99223 : Forces 14 118 13 [1,3,0,6,12,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140156 : Forces 14 118 14 [1,3,0,6,0,9,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140157 : Forces 14 118 14 [1,3,13,6,0,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140158 : Forces 14 118 14 [1,3,0,6,13,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140159 : Forces 14 118 14 [1,3,0,6,0,9,8,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step99224 : Forces 14 118 13 [1,3,0,6,0,9,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step140156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140157⟩, True.intro⟩, step140158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140160 : Forces 14 118 14 [1,3,0,6,0,9,8,0,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step140161 : Forces 14 118 14 [1,3,13,6,0,9,8,0,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140162 : Forces 14 118 14 [1,3,0,6,13,9,8,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step140163 : Forces 14 118 14 [1,3,0,6,0,9,8,13,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step99225 : Forces 14 118 13 [1,3,0,6,0,9,8,0,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step140160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140161⟩, True.intro⟩, step140162⟩, True.intro⟩, True.intro⟩, step140163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57929 : Forces 14 118 12 [1,3,0,6,0,9,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step99221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99222⟩, True.intro⟩, step99223⟩, True.intro⟩, True.intro⟩, step99224⟩, True.intro⟩, step99225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31543 : Forces 14 118 11 [1,3,0,6,0,9,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57925⟩, True.intro⟩, step57926⟩, True.intro⟩, True.intro⟩, step57927⟩, True.intro⟩, step57928⟩, step57929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57930 : Forces 14 118 12 [1,3,0,6,0,9,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57931 : Forces 14 118 12 [1,3,11,6,0,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57932 : Forces 14 118 12 [1,3,0,6,11,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step99226 : Forces 14 118 13 [1,3,0,6,0,9,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99227 : Forces 14 118 13 [1,3,12,6,0,9,8,11,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e3148),(1,p 0x1b2d6a2a525025271e3148)] ?_
  decide +kernel

theorem step140164 : Forces 14 118 14 [1,3,0,6,12,9,8,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140165 : Forces 14 118 14 [1,3,13,6,12,9,8,11,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step165198 : Forces 14 118 15 [1,3,0,6,12,9,8,11,13,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165199 : Forces 14 118 15 [1,3,14,6,12,9,8,11,13,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step165200 : Forces 14 118 15 [1,3,0,6,12,9,8,11,13,10,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step140166 : Forces 14 118 14 [1,3,0,6,12,9,8,11,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step165198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140167 : Forces 14 118 14 [1,3,0,6,12,9,8,11,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step99228 : Forces 14 118 13 [1,3,0,6,12,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step140164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140166⟩, True.intro⟩, step140167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140168 : Forces 14 118 14 [1,3,0,6,0,9,8,11,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140169 : Forces 14 118 14 [1,3,13,6,0,9,8,11,12,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step140170 : Forces 14 118 14 [1,3,0,6,13,9,8,11,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step140171 : Forces 14 118 14 [1,3,0,6,0,9,8,11,12,10,13,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step99229 : Forces 14 118 13 [1,3,0,6,0,9,8,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step140168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140169⟩, True.intro⟩, step140170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99230 : Forces 14 118 13 [1,3,0,6,0,9,8,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57933 : Forces 14 118 12 [1,3,0,6,0,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99227⟩, True.intro⟩, step99228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99229⟩, True.intro⟩, step99230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99231 : Forces 14 118 13 [1,3,0,6,0,9,8,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99232 : Forces 14 118 13 [1,3,12,6,0,9,8,0,11,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99233 : Forces 14 118 13 [1,3,0,6,12,9,8,0,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step140172 : Forces 14 118 14 [1,3,0,6,0,9,8,12,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140173 : Forces 14 118 14 [1,3,13,6,0,9,8,12,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step165201 : Forces 14 118 15 [1,3,0,6,13,9,8,12,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165202 : Forces 14 118 15 [1,3,14,6,13,9,8,12,11,10,0,5,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step165203 : Forces 14 118 15 [1,3,0,6,13,9,8,12,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step140174 : Forces 14 118 14 [1,3,0,6,13,9,8,12,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step165201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140175 : Forces 14 118 14 [1,3,0,6,0,9,8,12,11,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99234 : Forces 14 118 13 [1,3,0,6,0,9,8,12,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step140172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140173⟩, True.intro⟩, step140174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99235 : Forces 14 118 13 [1,3,0,6,0,9,8,0,11,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57934 : Forces 14 118 12 [1,3,0,6,0,9,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step99231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99232⟩, True.intro⟩, step99233⟩, True.intro⟩, True.intro⟩, step99234⟩, True.intro⟩, True.intro⟩, step99235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57935 : Forces 14 118 12 [1,3,0,6,0,9,8,0,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step31544 : Forces 14 118 11 [1,3,0,6,0,9,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step57930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57931⟩, True.intro⟩, step57932⟩, True.intro⟩, True.intro⟩, step57933⟩, step57934⟩, True.intro⟩, step57935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31545 : Forces 14 118 11 [1,3,0,6,0,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17275 : Forces 14 118 10 [1,3,0,6,0,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31540⟩, True.intro⟩, step31541⟩, True.intro⟩, True.intro⟩, step31542⟩, step31543⟩, step31544⟩, step31545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31546 : Forces 14 118 11 [1,3,0,6,0,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step31547 : Forces 14 118 11 [1,3,10,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step57936 : Forces 14 118 12 [1,3,0,6,10,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step57937 : Forces 14 118 12 [1,3,11,6,10,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step99236 : Forces 14 118 13 [1,3,0,6,10,11,8,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step99237 : Forces 14 118 13 [1,3,12,6,10,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step99238 : Forces 14 118 13 [1,3,0,6,10,11,8,9,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140176 : Forces 14 118 14 [1,3,0,6,10,11,8,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140177 : Forces 14 118 14 [1,3,13,6,10,11,8,9,0,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step140178 : Forces 14 118 14 [1,3,0,6,10,11,8,9,13,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step165204 : Forces 14 118 15 [1,3,0,6,10,11,8,9,0,12,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step165205 : Forces 14 118 15 [1,3,14,6,10,11,8,9,0,12,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step165206 : Forces 14 118 15 [1,3,0,6,10,11,8,9,14,12,13,5,2] [] Required := by
  refine collision 3 8 8 12 44 ?_
  decide +kernel

theorem step140179 : Forces 14 118 14 [1,3,0,6,10,11,8,9,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step165204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99239 : Forces 14 118 13 [1,3,0,6,10,11,8,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step140176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140178⟩, True.intro⟩, step140179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99240 : Forces 14 118 13 [1,3,0,6,10,11,8,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57938 : Forces 14 118 12 [1,3,0,6,10,11,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99238⟩, step99239⟩, step99240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99241 : Forces 14 118 13 [1,3,0,6,10,0,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99242 : Forces 14 118 13 [1,3,12,6,10,0,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step99243 : Forces 14 118 13 [1,3,0,6,10,12,8,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99244 : Forces 14 118 13 [1,3,0,6,10,0,8,9,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99245 : Forces 14 118 13 [1,3,0,6,10,0,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step57939 : Forces 14 118 12 [1,3,0,6,10,0,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99242⟩, True.intro⟩, True.intro⟩, step99243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99244⟩, step99245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99246 : Forces 14 118 13 [1,3,0,6,10,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99247 : Forces 14 118 13 [1,3,12,6,10,0,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140180 : Forces 14 118 14 [1,3,0,6,10,12,8,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140181 : Forces 14 118 14 [1,3,13,6,10,12,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step140182 : Forces 14 118 14 [1,3,0,6,10,12,8,9,13,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140183 : Forces 14 118 14 [1,3,0,6,10,12,8,9,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99248 : Forces 14 118 13 [1,3,0,6,10,12,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step140180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140182⟩, True.intro⟩, step140183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99249 : Forces 14 118 13 [1,3,0,6,10,0,8,9,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99250 : Forces 14 118 13 [1,3,0,6,10,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step57940 : Forces 14 118 12 [1,3,0,6,10,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99247⟩, True.intro⟩, True.intro⟩, step99248⟩, True.intro⟩, True.intro⟩, step99249⟩, True.intro⟩, step99250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57941 : Forces 14 118 12 [1,3,0,6,10,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31548 : Forces 14 118 11 [1,3,0,6,10,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57937⟩, True.intro⟩, True.intro⟩, step57938⟩, True.intro⟩, True.intro⟩, step57939⟩, step57940⟩, step57941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57942 : Forces 14 118 12 [1,3,0,6,0,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step57943 : Forces 14 118 12 [1,3,11,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step57944 : Forces 14 118 12 [1,3,0,6,11,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step99251 : Forces 14 118 13 [1,3,0,6,0,10,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99252 : Forces 14 118 13 [1,3,12,6,0,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99253 : Forces 14 118 13 [1,3,0,6,12,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step140184 : Forces 14 118 14 [1,3,0,6,0,10,8,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140185 : Forces 14 118 14 [1,3,13,6,0,10,8,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140186 : Forces 14 118 14 [1,3,0,6,13,10,8,9,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140187 : Forces 14 118 14 [1,3,0,6,0,10,8,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99254 : Forces 14 118 13 [1,3,0,6,0,10,8,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step140184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140185⟩, True.intro⟩, step140186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99255 : Forces 14 118 13 [1,3,0,6,0,10,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step57945 : Forces 14 118 12 [1,3,0,6,0,10,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99252⟩, True.intro⟩, step99253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99254⟩, step99255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99256 : Forces 14 118 13 [1,3,0,6,0,10,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99257 : Forces 14 118 13 [1,3,12,6,0,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99258 : Forces 14 118 13 [1,3,0,6,12,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step140188 : Forces 14 118 14 [1,3,0,6,0,10,8,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140189 : Forces 14 118 14 [1,3,13,6,0,10,8,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140190 : Forces 14 118 14 [1,3,0,6,13,10,8,9,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140191 : Forces 14 118 14 [1,3,0,6,0,10,8,9,12,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step99259 : Forces 14 118 13 [1,3,0,6,0,10,8,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step140188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140189⟩, True.intro⟩, step140190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99260 : Forces 14 118 13 [1,3,0,6,0,10,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step57946 : Forces 14 118 12 [1,3,0,6,0,10,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99257⟩, True.intro⟩, step99258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99259⟩, True.intro⟩, step99260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57947 : Forces 14 118 12 [1,3,0,6,0,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31549 : Forces 14 118 11 [1,3,0,6,0,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57943⟩, True.intro⟩, step57944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57945⟩, step57946⟩, step57947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57948 : Forces 14 118 12 [1,3,0,6,0,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step57949 : Forces 14 118 12 [1,3,11,6,0,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step57950 : Forces 14 118 12 [1,3,0,6,11,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step57951 : Forces 14 118 12 [1,3,0,6,0,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step99261 : Forces 14 118 13 [1,3,0,6,0,0,8,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99262 : Forces 14 118 13 [1,3,12,6,0,0,8,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99263 : Forces 14 118 13 [1,3,0,6,12,0,8,9,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step140192 : Forces 14 118 14 [1,3,0,6,0,12,8,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140193 : Forces 14 118 14 [1,3,13,6,0,12,8,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140194 : Forces 14 118 14 [1,3,0,6,13,12,8,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140195 : Forces 14 118 14 [1,3,0,6,0,12,8,9,10,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99264 : Forces 14 118 13 [1,3,0,6,0,12,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step140192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140193⟩, True.intro⟩, step140194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99265 : Forces 14 118 13 [1,3,0,6,0,0,8,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57952 : Forces 14 118 12 [1,3,0,6,0,0,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step99261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99262⟩, True.intro⟩, step99263⟩, step99264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99266 : Forces 14 118 13 [1,3,0,6,0,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99267 : Forces 14 118 13 [1,3,12,6,0,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99268 : Forces 14 118 13 [1,3,0,6,12,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140196 : Forces 14 118 14 [1,3,0,6,0,12,8,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140197 : Forces 14 118 14 [1,3,13,6,0,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140198 : Forces 14 118 14 [1,3,0,6,13,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140199 : Forces 14 118 14 [1,3,0,6,0,12,8,9,10,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step99269 : Forces 14 118 13 [1,3,0,6,0,12,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step140196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140197⟩, True.intro⟩, step140198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99270 : Forces 14 118 13 [1,3,0,6,0,0,8,9,10,12,11,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step57953 : Forces 14 118 12 [1,3,0,6,0,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step99266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99267⟩, True.intro⟩, step99268⟩, step99269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31550 : Forces 14 118 11 [1,3,0,6,0,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57949⟩, True.intro⟩, step57950⟩, step57951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57952⟩, step57953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57954 : Forces 14 118 12 [1,3,0,6,0,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step57955 : Forces 14 118 12 [1,3,11,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step57956 : Forces 14 118 12 [1,3,0,6,11,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step99271 : Forces 14 118 13 [1,3,0,6,0,11,8,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99272 : Forces 14 118 13 [1,3,12,6,0,11,8,9,0,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938f18a40a51852882942),(1,p 0x366ad454a4a04a4e3462902946)] ?_
  decide +kernel

theorem step140200 : Forces 14 118 14 [1,3,0,6,12,11,8,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140201 : Forces 14 118 14 [1,3,13,6,12,11,8,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step140202 : Forces 14 118 14 [1,3,0,6,12,11,8,9,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140203 : Forces 14 118 14 [1,3,0,6,12,11,8,9,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step99273 : Forces 14 118 13 [1,3,0,6,12,11,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step140200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140202⟩, True.intro⟩, step140203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140204 : Forces 14 118 14 [1,3,0,6,0,11,8,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140205 : Forces 14 118 14 [1,3,13,6,0,11,8,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step140206 : Forces 14 118 14 [1,3,0,6,13,11,8,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step140207 : Forces 14 118 14 [1,3,0,6,0,11,8,9,12,10,13,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step99274 : Forces 14 118 13 [1,3,0,6,0,11,8,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step140204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140205⟩, True.intro⟩, step140206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99275 : Forces 14 118 13 [1,3,0,6,0,11,8,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57957 : Forces 14 118 12 [1,3,0,6,0,11,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99272⟩, True.intro⟩, step99273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99274⟩, True.intro⟩, step99275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99276 : Forces 14 118 13 [1,3,0,6,0,0,8,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99277 : Forces 14 118 13 [1,3,12,6,0,0,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99278 : Forces 14 118 13 [1,3,0,6,12,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99279 : Forces 14 118 13 [1,3,0,6,0,12,8,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99280 : Forces 14 118 13 [1,3,0,6,0,0,8,9,11,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step57958 : Forces 14 118 12 [1,3,0,6,0,0,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step99276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99277⟩, True.intro⟩, step99278⟩, step99279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99281 : Forces 14 118 13 [1,3,0,6,0,0,8,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step99282 : Forces 14 118 13 [1,3,12,6,0,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99283 : Forces 14 118 13 [1,3,0,6,12,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140208 : Forces 14 118 14 [1,3,0,6,0,12,8,9,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step140209 : Forces 14 118 14 [1,3,13,6,0,12,8,9,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step165207 : Forces 14 118 15 [1,3,0,6,13,12,8,9,0,10,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step165208 : Forces 14 118 15 [1,3,14,6,13,12,8,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165209 : Forces 14 118 15 [1,3,0,6,13,12,8,9,14,10,11,5,2] [] Required := by
  refine collision 4 8 8 13 42 ?_
  decide +kernel

theorem step140210 : Forces 14 118 14 [1,3,0,6,13,12,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step165207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140211 : Forces 14 118 14 [1,3,0,6,0,12,8,9,13,10,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step99284 : Forces 14 118 13 [1,3,0,6,0,12,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step140208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140209⟩, True.intro⟩, step140210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99285 : Forces 14 118 13 [1,3,0,6,0,0,8,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step57959 : Forces 14 118 12 [1,3,0,6,0,0,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step99281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99282⟩, True.intro⟩, step99283⟩, step99284⟩, True.intro⟩, True.intro⟩, step99285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31551 : Forces 14 118 11 [1,3,0,6,0,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step57954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57955⟩, True.intro⟩, step57956⟩, step57957⟩, True.intro⟩, True.intro⟩, step57958⟩, True.intro⟩, step57959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31552 : Forces 14 118 11 [1,3,0,6,0,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17276 : Forces 14 118 10 [1,3,0,6,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31547⟩, True.intro⟩, step31548⟩, step31549⟩, True.intro⟩, True.intro⟩, step31550⟩, step31551⟩, step31552⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
