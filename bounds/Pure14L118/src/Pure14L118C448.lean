import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32155 : Forces 14 118 11 [1,3,0,0,0,6,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step32156 : Forces 14 118 11 [1,3,10,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step59946 : Forces 14 118 12 [1,3,0,10,0,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59947 : Forces 14 118 12 [1,3,11,10,0,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103153 : Forces 14 118 13 [1,3,0,10,11,6,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103154 : Forces 14 118 13 [1,3,12,10,11,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103155 : Forces 14 118 13 [1,3,0,10,11,6,9,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143392 : Forces 14 118 14 [1,3,0,10,11,6,9,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143393 : Forces 14 118 14 [1,3,13,10,11,6,9,0,8,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step143394 : Forces 14 118 14 [1,3,0,10,11,6,9,13,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143395 : Forces 14 118 14 [1,3,0,10,11,6,9,0,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103156 : Forces 14 118 13 [1,3,0,10,11,6,9,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143394⟩, True.intro⟩, True.intro⟩, step143395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103157 : Forces 14 118 13 [1,3,0,10,11,6,9,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59948 : Forces 14 118 12 [1,3,0,10,11,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103155⟩, True.intro⟩, step103156⟩, step103157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103158 : Forces 14 118 13 [1,3,0,10,0,6,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103159 : Forces 14 118 13 [1,3,12,10,0,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step103160 : Forces 14 118 13 [1,3,0,10,12,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step103161 : Forces 14 118 13 [1,3,0,10,0,6,9,11,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103162 : Forces 14 118 13 [1,3,0,10,0,6,9,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59949 : Forces 14 118 12 [1,3,0,10,0,6,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103159⟩, True.intro⟩, step103160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103161⟩, step103162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103163 : Forces 14 118 13 [1,3,0,10,0,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103164 : Forces 14 118 13 [1,3,12,10,0,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143396 : Forces 14 118 14 [1,3,0,10,12,6,9,0,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143397 : Forces 14 118 14 [1,3,13,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step143398 : Forces 14 118 14 [1,3,0,10,12,6,9,13,8,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143399 : Forces 14 118 14 [1,3,0,10,12,6,9,0,8,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103165 : Forces 14 118 13 [1,3,0,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143398⟩, True.intro⟩, True.intro⟩, step143399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143400 : Forces 14 118 14 [1,3,0,10,0,6,9,12,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143401 : Forces 14 118 14 [1,3,13,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step143402 : Forces 14 118 14 [1,3,0,10,13,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143403 : Forces 14 118 14 [1,3,0,10,0,6,9,12,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103166 : Forces 14 118 13 [1,3,0,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143401⟩, True.intro⟩, step143402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103167 : Forces 14 118 13 [1,3,0,10,0,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59950 : Forces 14 118 12 [1,3,0,10,0,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103164⟩, True.intro⟩, step103165⟩, True.intro⟩, True.intro⟩, step103166⟩, True.intro⟩, True.intro⟩, step103167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103168 : Forces 14 118 13 [1,3,0,10,0,6,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103169 : Forces 14 118 13 [1,3,12,10,0,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103170 : Forces 14 118 13 [1,3,0,10,12,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step143404 : Forces 14 118 14 [1,3,0,10,0,6,9,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143405 : Forces 14 118 14 [1,3,13,10,0,6,9,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143406 : Forces 14 118 14 [1,3,0,10,13,6,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step143407 : Forces 14 118 14 [1,3,0,10,0,6,9,12,8,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step103171 : Forces 14 118 13 [1,3,0,10,0,6,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step143404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143405⟩, True.intro⟩, step143406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103172 : Forces 14 118 13 [1,3,0,10,0,6,9,0,8,12,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59951 : Forces 14 118 12 [1,3,0,10,0,6,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step103168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103169⟩, True.intro⟩, step103170⟩, True.intro⟩, True.intro⟩, step103171⟩, True.intro⟩, step103172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32157 : Forces 14 118 11 [1,3,0,10,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59947⟩, True.intro⟩, step59948⟩, True.intro⟩, True.intro⟩, step59949⟩, True.intro⟩, step59950⟩, step59951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59952 : Forces 14 118 12 [1,3,0,0,10,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59953 : Forces 14 118 12 [1,3,11,0,10,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103173 : Forces 14 118 13 [1,3,0,11,10,6,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103174 : Forces 14 118 13 [1,3,12,11,10,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103175 : Forces 14 118 13 [1,3,0,11,10,6,9,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143408 : Forces 14 118 14 [1,3,0,11,10,6,9,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143409 : Forces 14 118 14 [1,3,13,11,10,6,9,0,8,12,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step143410 : Forces 14 118 14 [1,3,0,11,10,6,9,13,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143411 : Forces 14 118 14 [1,3,0,11,10,6,9,0,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103176 : Forces 14 118 13 [1,3,0,11,10,6,9,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143410⟩, True.intro⟩, True.intro⟩, step143411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143412 : Forces 14 118 14 [1,3,0,11,10,6,9,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step143413 : Forces 14 118 14 [1,3,13,11,10,6,9,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143414 : Forces 14 118 14 [1,3,0,11,10,6,9,13,8,0,12,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143415 : Forces 14 118 14 [1,3,0,11,10,6,9,0,8,13,12,5,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step103177 : Forces 14 118 13 [1,3,0,11,10,6,9,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step143412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143414⟩, True.intro⟩, step143415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59954 : Forces 14 118 12 [1,3,0,11,10,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103175⟩, True.intro⟩, step103176⟩, step103177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103178 : Forces 14 118 13 [1,3,0,0,10,6,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step103179 : Forces 14 118 13 [1,3,12,0,10,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103180 : Forces 14 118 13 [1,3,0,12,10,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step103181 : Forces 14 118 13 [1,3,0,0,10,6,9,11,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step103182 : Forces 14 118 13 [1,3,0,0,10,6,9,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59955 : Forces 14 118 12 [1,3,0,0,10,6,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103179⟩, step103180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103181⟩, step103182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103183 : Forces 14 118 13 [1,3,0,0,10,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103184 : Forces 14 118 13 [1,3,12,0,10,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143416 : Forces 14 118 14 [1,3,0,12,10,6,9,0,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143417 : Forces 14 118 14 [1,3,13,12,10,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step143418 : Forces 14 118 14 [1,3,0,12,10,6,9,13,8,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143419 : Forces 14 118 14 [1,3,0,12,10,6,9,0,8,11,13,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step103185 : Forces 14 118 13 [1,3,0,12,10,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143418⟩, True.intro⟩, True.intro⟩, step143419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143420 : Forces 14 118 14 [1,3,0,0,10,6,9,12,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143421 : Forces 14 118 14 [1,3,13,0,10,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step143422 : Forces 14 118 14 [1,3,0,13,10,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step143423 : Forces 14 118 14 [1,3,0,0,10,6,9,12,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103186 : Forces 14 118 13 [1,3,0,0,10,6,9,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143421⟩, step143422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103187 : Forces 14 118 13 [1,3,0,0,10,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59956 : Forces 14 118 12 [1,3,0,0,10,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103184⟩, step103185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103186⟩, True.intro⟩, True.intro⟩, step103187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59957 : Forces 14 118 12 [1,3,0,0,10,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32158 : Forces 14 118 11 [1,3,0,0,10,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59953⟩, step59954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59955⟩, True.intro⟩, step59956⟩, step59957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59958 : Forces 14 118 12 [1,3,0,0,0,6,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step59959 : Forces 14 118 12 [1,3,11,0,0,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103188 : Forces 14 118 13 [1,3,0,11,0,6,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103189 : Forces 14 118 13 [1,3,12,11,0,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step103190 : Forces 14 118 13 [1,3,0,11,12,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step143424 : Forces 14 118 14 [1,3,0,11,0,6,9,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143425 : Forces 14 118 14 [1,3,13,11,0,6,9,10,8,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step143426 : Forces 14 118 14 [1,3,0,11,13,6,9,10,8,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143427 : Forces 14 118 14 [1,3,0,11,0,6,9,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103191 : Forces 14 118 13 [1,3,0,11,0,6,9,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143425⟩, True.intro⟩, step143426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103192 : Forces 14 118 13 [1,3,0,11,0,6,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59960 : Forces 14 118 12 [1,3,0,11,0,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103189⟩, True.intro⟩, step103190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103191⟩, step103192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103193 : Forces 14 118 13 [1,3,0,0,11,6,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step103194 : Forces 14 118 13 [1,3,12,0,11,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143428 : Forces 14 118 14 [1,3,0,12,11,6,9,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step143429 : Forces 14 118 14 [1,3,13,12,11,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step143430 : Forces 14 118 14 [1,3,0,12,11,6,9,10,8,13,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step143431 : Forces 14 118 14 [1,3,0,12,11,6,9,10,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step103195 : Forces 14 118 13 [1,3,0,12,11,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step143428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143430⟩, step143431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143432 : Forces 14 118 14 [1,3,0,0,11,6,9,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143433 : Forces 14 118 14 [1,3,13,0,11,6,9,10,8,12,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step143434 : Forces 14 118 14 [1,3,0,13,11,6,9,10,8,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143435 : Forces 14 118 14 [1,3,0,0,11,6,9,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103196 : Forces 14 118 13 [1,3,0,0,11,6,9,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143433⟩, step143434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103197 : Forces 14 118 13 [1,3,0,0,11,6,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59961 : Forces 14 118 12 [1,3,0,0,11,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103194⟩, step103195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103196⟩, step103197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59962 : Forces 14 118 12 [1,3,0,0,0,6,9,10,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59963 : Forces 14 118 12 [1,3,0,0,0,6,9,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32159 : Forces 14 118 11 [1,3,0,0,0,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59959⟩, step59960⟩, step59961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59962⟩, step59963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59964 : Forces 14 118 12 [1,3,0,0,0,6,9,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step59965 : Forces 14 118 12 [1,3,11,0,0,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step103198 : Forces 14 118 13 [1,3,0,11,0,6,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103199 : Forces 14 118 13 [1,3,12,11,0,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step103200 : Forces 14 118 13 [1,3,0,11,12,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step143436 : Forces 14 118 14 [1,3,0,11,0,6,9,12,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143437 : Forces 14 118 14 [1,3,13,11,0,6,9,12,8,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step143438 : Forces 14 118 14 [1,3,0,11,13,6,9,12,8,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143439 : Forces 14 118 14 [1,3,0,11,0,6,9,12,8,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103201 : Forces 14 118 13 [1,3,0,11,0,6,9,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143437⟩, True.intro⟩, step143438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103202 : Forces 14 118 13 [1,3,0,11,0,6,9,0,8,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59966 : Forces 14 118 12 [1,3,0,11,0,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103199⟩, True.intro⟩, step103200⟩, True.intro⟩, True.intro⟩, step103201⟩, True.intro⟩, True.intro⟩, step103202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103203 : Forces 14 118 13 [1,3,0,0,11,6,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103204 : Forces 14 118 13 [1,3,12,0,11,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143440 : Forces 14 118 14 [1,3,0,12,11,6,9,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143441 : Forces 14 118 14 [1,3,13,12,11,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step143442 : Forces 14 118 14 [1,3,0,12,11,6,9,13,8,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143443 : Forces 14 118 14 [1,3,0,12,11,6,9,0,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103205 : Forces 14 118 13 [1,3,0,12,11,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143442⟩, True.intro⟩, True.intro⟩, step143443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143444 : Forces 14 118 14 [1,3,0,0,11,6,9,12,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143445 : Forces 14 118 14 [1,3,13,0,11,6,9,12,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step143446 : Forces 14 118 14 [1,3,0,13,11,6,9,12,8,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143447 : Forces 14 118 14 [1,3,0,0,11,6,9,12,8,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103206 : Forces 14 118 13 [1,3,0,0,11,6,9,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143445⟩, step143446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103207 : Forces 14 118 13 [1,3,0,0,11,6,9,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59967 : Forces 14 118 12 [1,3,0,0,11,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103204⟩, step103205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103206⟩, True.intro⟩, True.intro⟩, step103207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103208 : Forces 14 118 13 [1,3,0,0,0,6,9,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step103209 : Forces 14 118 13 [1,3,12,0,0,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143448 : Forces 14 118 14 [1,3,0,12,0,6,9,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143449 : Forces 14 118 14 [1,3,13,12,0,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step143450 : Forces 14 118 14 [1,3,0,12,13,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143451 : Forces 14 118 14 [1,3,0,12,0,6,9,11,8,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step103210 : Forces 14 118 13 [1,3,0,12,0,6,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143449⟩, True.intro⟩, step143450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103211 : Forces 14 118 13 [1,3,0,0,12,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103212 : Forces 14 118 13 [1,3,0,0,0,6,9,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59968 : Forces 14 118 12 [1,3,0,0,0,6,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103209⟩, step103210⟩, step103211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59969 : Forces 14 118 12 [1,3,0,0,0,6,9,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32160 : Forces 14 118 11 [1,3,0,0,0,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59965⟩, step59966⟩, step59967⟩, True.intro⟩, True.intro⟩, step59968⟩, True.intro⟩, True.intro⟩, step59969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32161 : Forces 14 118 11 [1,3,0,0,0,6,9,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17404 : Forces 14 118 10 [1,3,0,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32156⟩, step32157⟩, step32158⟩, True.intro⟩, True.intro⟩, step32159⟩, True.intro⟩, step32160⟩, step32161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32162 : Forces 14 118 11 [1,3,0,0,0,6,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step59970 : Forces 14 118 12 [1,3,10,0,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step103213 : Forces 14 118 13 [1,3,10,11,0,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step103214 : Forces 14 118 13 [1,3,10,11,12,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step103215 : Forces 14 118 13 [1,3,10,11,0,6,12,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step176373 : Forces 14 118 16 [1,3,10,11,0,6,0,9,8,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176374 : Forces 14 118 16 [1,3,10,11,15,6,0,9,8,12,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step176375 : Forces 14 118 16 [1,3,10,11,0,6,15,9,8,12,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step176376 : Forces 14 118 16 [1,3,10,11,0,6,0,9,8,12,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166014 : Forces 14 118 15 [1,3,10,11,0,6,0,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step176373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176374⟩, True.intro⟩, step176375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143452 : Forces 14 118 14 [1,3,10,11,0,6,0,9,8,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166014
  decide +kernel

theorem step103216 : Forces 14 118 13 [1,3,10,11,0,6,0,9,8,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143452
  decide +kernel

theorem step103217 : Forces 14 118 13 [1,3,10,11,0,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59971 : Forces 14 118 12 [1,3,10,11,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103214⟩, True.intro⟩, step103215⟩, True.intro⟩, True.intro⟩, step103216⟩, step103217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59972 : Forces 14 118 12 [1,3,10,0,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59973 : Forces 14 118 12 [1,3,10,0,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step103218 : Forces 14 118 13 [1,3,10,0,0,6,0,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176377 : Forces 14 118 16 [1,3,10,12,0,6,0,9,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182381 : Forces 14 118 17 [1,3,10,12,15,6,0,9,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182382 : Forces 14 118 17 [1,3,10,12,15,6,16,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step182383 : Forces 14 118 17 [1,3,10,12,15,6,0,9,8,11,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176378 : Forces 14 118 16 [1,3,10,12,15,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182384 : Forces 14 118 17 [1,3,10,12,0,6,15,9,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182385 : Forces 14 118 17 [1,3,10,12,16,6,15,9,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182386 : Forces 14 118 17 [1,3,10,12,0,6,15,9,8,11,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176379 : Forces 14 118 16 [1,3,10,12,0,6,15,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176380 : Forces 14 118 16 [1,3,10,12,0,6,0,9,8,11,15,5,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step166015 : Forces 14 118 15 [1,3,10,12,0,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176378⟩, True.intro⟩, step176379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143453 : Forces 14 118 14 [1,3,10,12,0,6,0,9,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166015
  decide +kernel

theorem step103219 : Forces 14 118 13 [1,3,10,12,0,6,0,9,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143453
  decide +kernel

theorem step103220 : Forces 14 118 13 [1,3,10,0,12,6,0,9,8,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step103221 : Forces 14 118 13 [1,3,10,0,0,6,12,9,8,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step103222 : Forces 14 118 13 [1,3,10,0,0,6,0,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59974 : Forces 14 118 12 [1,3,10,0,0,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103219⟩, step103220⟩, True.intro⟩, step103221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59975 : Forces 14 118 12 [1,3,10,0,0,6,0,9,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step32163 : Forces 14 118 11 [1,3,10,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59971⟩, step59972⟩, True.intro⟩, step59973⟩, True.intro⟩, True.intro⟩, step59974⟩, step59975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59976 : Forces 14 118 12 [1,3,0,10,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103223 : Forces 14 118 13 [1,3,11,10,0,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step103224 : Forces 14 118 13 [1,3,11,10,12,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step103225 : Forces 14 118 13 [1,3,11,10,0,6,12,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step143454 : Forces 14 118 14 [1,3,11,10,0,6,0,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143455 : Forces 14 118 14 [1,3,11,10,13,6,0,9,8,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143456 : Forces 14 118 14 [1,3,11,10,0,6,13,9,8,12,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step143457 : Forces 14 118 14 [1,3,11,10,0,6,0,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103226 : Forces 14 118 13 [1,3,11,10,0,6,0,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143455⟩, True.intro⟩, step143456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103227 : Forces 14 118 13 [1,3,11,10,0,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59977 : Forces 14 118 12 [1,3,11,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103224⟩, True.intro⟩, step103225⟩, True.intro⟩, True.intro⟩, step103226⟩, step103227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59978 : Forces 14 118 12 [1,3,0,10,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59979 : Forces 14 118 12 [1,3,0,10,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step103228 : Forces 14 118 13 [1,3,0,10,0,6,0,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143458 : Forces 14 118 14 [1,3,12,10,0,6,0,9,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143459 : Forces 14 118 14 [1,3,12,10,13,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143460 : Forces 14 118 14 [1,3,12,10,0,6,13,9,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step143461 : Forces 14 118 14 [1,3,12,10,0,6,0,9,8,11,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x1320e61a3148),(1,p 0x447398314a),(2,p 0x739c314a)] ?_
  decide +kernel

theorem step103229 : Forces 14 118 13 [1,3,12,10,0,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143459⟩, True.intro⟩, step143460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103230 : Forces 14 118 13 [1,3,0,10,12,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step143462 : Forces 14 118 14 [1,3,0,10,0,6,12,9,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143463 : Forces 14 118 14 [1,3,13,10,0,6,12,9,8,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step143464 : Forces 14 118 14 [1,3,0,10,13,6,12,9,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143465 : Forces 14 118 14 [1,3,0,10,0,6,12,9,8,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103231 : Forces 14 118 13 [1,3,0,10,0,6,12,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143463⟩, True.intro⟩, step143464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103232 : Forces 14 118 13 [1,3,0,10,0,6,0,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59980 : Forces 14 118 12 [1,3,0,10,0,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103229⟩, True.intro⟩, step103230⟩, True.intro⟩, step103231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103233 : Forces 14 118 13 [1,3,0,10,0,6,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103234 : Forces 14 118 13 [1,3,12,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103235 : Forces 14 118 13 [1,3,0,10,12,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step103236 : Forces 14 118 13 [1,3,0,10,0,6,12,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103237 : Forces 14 118 13 [1,3,0,10,0,6,0,9,8,12,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step59981 : Forces 14 118 12 [1,3,0,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step103233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103234⟩, True.intro⟩, step103235⟩, True.intro⟩, step103236⟩, True.intro⟩, True.intro⟩, step103237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32164 : Forces 14 118 11 [1,3,0,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59977⟩, True.intro⟩, step59978⟩, True.intro⟩, step59979⟩, True.intro⟩, True.intro⟩, step59980⟩, step59981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59982 : Forces 14 118 12 [1,3,0,0,10,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step103238 : Forces 14 118 13 [1,3,11,0,10,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step103239 : Forces 14 118 13 [1,3,11,12,10,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step103240 : Forces 14 118 13 [1,3,11,0,10,6,12,9,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step143466 : Forces 14 118 14 [1,3,11,0,10,6,0,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143467 : Forces 14 118 14 [1,3,11,13,10,6,0,9,8,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143468 : Forces 14 118 14 [1,3,11,0,10,6,13,9,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143469 : Forces 14 118 14 [1,3,11,0,10,6,0,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103241 : Forces 14 118 13 [1,3,11,0,10,6,0,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143467⟩, True.intro⟩, True.intro⟩, step143468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103242 : Forces 14 118 13 [1,3,11,0,10,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59983 : Forces 14 118 12 [1,3,11,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103239⟩, True.intro⟩, True.intro⟩, step103240⟩, True.intro⟩, True.intro⟩, step103241⟩, step103242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103243 : Forces 14 118 13 [1,3,0,11,10,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step103244 : Forces 14 118 13 [1,3,12,11,10,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103245 : Forces 14 118 13 [1,3,0,11,10,6,12,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step103246 : Forces 14 118 13 [1,3,0,11,10,6,0,9,8,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103247 : Forces 14 118 13 [1,3,0,11,10,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59984 : Forces 14 118 12 [1,3,0,11,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103245⟩, True.intro⟩, True.intro⟩, step103246⟩, step103247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59985 : Forces 14 118 12 [1,3,0,0,10,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step103248 : Forces 14 118 13 [1,3,0,0,10,6,0,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103249 : Forces 14 118 13 [1,3,12,0,10,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103250 : Forces 14 118 13 [1,3,0,12,10,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step103251 : Forces 14 118 13 [1,3,0,0,10,6,12,9,8,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step103252 : Forces 14 118 13 [1,3,0,0,10,6,0,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59986 : Forces 14 118 12 [1,3,0,0,10,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103249⟩, step103250⟩, True.intro⟩, True.intro⟩, step103251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59987 : Forces 14 118 12 [1,3,0,0,10,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32165 : Forces 14 118 11 [1,3,0,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59983⟩, step59984⟩, True.intro⟩, True.intro⟩, step59985⟩, True.intro⟩, True.intro⟩, step59986⟩, step59987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59988 : Forces 14 118 12 [1,3,0,0,0,6,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step59989 : Forces 14 118 12 [1,3,11,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step103253 : Forces 14 118 13 [1,3,0,11,0,6,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103254 : Forces 14 118 13 [1,3,12,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step143470 : Forces 14 118 14 [1,3,0,11,12,6,10,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step143471 : Forces 14 118 14 [1,3,13,11,12,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step143472 : Forces 14 118 14 [1,3,0,11,12,6,10,9,8,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143473 : Forces 14 118 14 [1,3,0,11,12,6,10,9,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103255 : Forces 14 118 13 [1,3,0,11,12,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step143470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143472⟩, step143473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143474 : Forces 14 118 14 [1,3,0,11,0,6,10,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143475 : Forces 14 118 14 [1,3,13,11,0,6,10,9,8,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step143476 : Forces 14 118 14 [1,3,0,11,13,6,10,9,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143477 : Forces 14 118 14 [1,3,0,11,0,6,10,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103256 : Forces 14 118 13 [1,3,0,11,0,6,10,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143475⟩, True.intro⟩, step143476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103257 : Forces 14 118 13 [1,3,0,11,0,6,10,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59990 : Forces 14 118 12 [1,3,0,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103254⟩, True.intro⟩, step103255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103256⟩, step103257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59991 : Forces 14 118 12 [1,3,0,0,11,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59992 : Forces 14 118 12 [1,3,0,0,0,6,10,9,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59993 : Forces 14 118 12 [1,3,0,0,0,6,10,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32166 : Forces 14 118 11 [1,3,0,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59989⟩, step59990⟩, step59991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59992⟩, step59993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59994 : Forces 14 118 12 [1,3,0,0,0,6,0,9,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step103258 : Forces 14 118 13 [1,3,11,0,0,6,0,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step103259 : Forces 14 118 13 [1,3,11,12,0,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103260 : Forces 14 118 13 [1,3,11,0,12,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103261 : Forces 14 118 13 [1,3,11,0,0,6,12,9,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103262 : Forces 14 118 13 [1,3,11,0,0,6,0,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59995 : Forces 14 118 12 [1,3,11,0,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103259⟩, step103260⟩, True.intro⟩, step103261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103263 : Forces 14 118 13 [1,3,0,11,0,6,0,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step103264 : Forces 14 118 13 [1,3,12,11,0,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103265 : Forces 14 118 13 [1,3,0,11,12,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103266 : Forces 14 118 13 [1,3,0,11,0,6,12,9,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103267 : Forces 14 118 13 [1,3,0,11,0,6,0,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59996 : Forces 14 118 12 [1,3,0,11,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103264⟩, True.intro⟩, step103265⟩, True.intro⟩, step103266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59997 : Forces 14 118 12 [1,3,0,0,11,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59998 : Forces 14 118 12 [1,3,0,0,0,6,11,9,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step59999 : Forces 14 118 12 [1,3,0,0,0,6,0,9,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32167 : Forces 14 118 11 [1,3,0,0,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59995⟩, step59996⟩, step59997⟩, True.intro⟩, step59998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32168 : Forces 14 118 11 [1,3,0,0,0,6,0,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17405 : Forces 14 118 10 [1,3,0,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32163⟩, step32164⟩, step32165⟩, True.intro⟩, step32166⟩, True.intro⟩, True.intro⟩, step32167⟩, step32168⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
